import OddRank

namespace DoubleFactorial.Odd.Rank

/-- Product of all odd integers at most n. For even n this is (n-1)!!. -/
def odds : Nat → Nat
  | 0 => 1
  | n+1 => (if (n+1)%2 = 1 then n+1 else 1) * odds n

theorem oddsEq {n : Nat} (o : n%2=1) : odds n = df n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => rfl
    | n+2 =>
      rw [odds,ite_eq_left o,odds,ite_eq_right (by omega),Nat.one_mul,
        ih n (by omega) (by omega),df]

/-- Remove the odd multiples of p. Their quotients are the odd integers
    up through floor(n/p). -/
theorem layer {p : Nat} (prime : PrimeDivisor p) (op : p%2=1) (n : Nat) :
    ∃ r, odds n = p^half (n/p) * odds (n/p) * r ∧ p.Coprime r := by
  have pp := prime.1
  induction n with
  | zero => exact ⟨1,by simp [odds,half],Nat.coprime_one_right _⟩
  | succ n ih =>
    obtain ⟨r,e,co⟩ := ih
    rw [odds,e]
    by_cases d : p ∣ n+1
    · obtain ⟨j,h⟩ := d
      cases j with
      | zero => rw [Nat.mul_zero] at h; omega
      | succ j =>
        have a : (n+1)/p=j+1 := by rw [h,Nat.mul_div_right _ pp]
        have b : n/p=j := by
          apply Nat.div_eq_of_lt_le
          · rw [Nat.mul_comm,Nat.succ_mul] at h
            omega
          · rw [Nat.mul_comm]; omega
        have par : (n+1)%2=(j+1)%2 := by rw [h,Nat.mul_mod,op,Nat.one_mul,Nat.mod_mod]
        refine ⟨r,?_,co⟩
        rw [a,b,par,odds]
        by_cases oj : (j+1)%2=1
        · rw [ite_eq_left oj,ite_eq_left oj,h,show half (j+1) = half j + 1 by unfold half; omega,Nat.pow_succ]
          ac_rfl
        · rw [ite_eq_right oj,ite_eq_right oj,Nat.one_mul,Nat.one_mul,
            show half (j+1)=half j by unfold half; omega]
    · have same : (n+1)/p=n/p := by
        have z := Nat.div_mul_le_self (n+1) p
        have neq : (n+1)/p*p ≠ n+1 := by
          intro e
          exact d ⟨(n+1)/p,by rw [Nat.mul_comm,e]⟩
        exact Nat.le_antisymm ((Nat.le_div_iff_mul_le pp).mpr (by omega))
          (Nat.div_le_div_right (by omega))
      rw [same]
      by_cases o : (n+1)%2=1
      · rw [ite_eq_left o]
        exact ⟨(n+1)*r,by ac_rfl,((prime.2 _).resolve_left d).mul_right co⟩
      · rw [ite_eq_right o,Nat.one_mul]
        exact ⟨r,rfl,co⟩

def Exact (p a x : Nat) := ∃ r, x=p^a*r ∧ p.Coprime r

theorem Exact.mul {p a b x y : Nat} (hx : Exact p a x) (hy : Exact p b y) :
    Exact p (a+b) (x*y) := by
  obtain ⟨r,rfl,hr⟩ := hx
  obtain ⟨s,rfl,hs⟩ := hy
  exact ⟨r*s,by rw [Nat.pow_add]; ac_rfl,hr.mul_right hs⟩

theorem Exact.pow {p a x : Nat} (h : Exact p a x) (k : Nat) : Exact p (k*a) (x^k) := by
  obtain ⟨r,rfl,hr⟩ := h
  exact ⟨r^k,by rw [Nat.mul_pow,Nat.mul_comm k a,Nat.pow_mul],hr.pow_right _⟩

theorem Exact.iff {p a x k : Nat} (h : Exact p a x) (hp : 1<p) : p^k ∣ x ↔ k ≤ a := by
  obtain ⟨r,rfl,hr⟩ := h
  exact ⟨fun d => (Nat.pow_dvd_pow_iff_le_right hp).mp
    ((hr.pow_left _).dvd_of_dvd_mul_right d),
    fun le => Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ le) _⟩

theorem oddsExact {p : Nat} (prime : PrimeDivisor p) (op : p%2=1) (hp : 1<p) (n : Nat) :
    Exact p (ord p n) (odds n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · subst n
      rw [zero (by omega : 0<p)]
      exact ⟨1,rfl,Nat.coprime_one_right _⟩
    obtain ⟨s,eqn,hs⟩ := layer prime op n
    obtain ⟨r,eqr,hr⟩ := ih (n/p) (Nat.div_lt_self (by omega) hp)
    refine ⟨r*s,?_,hr.mul_right hs⟩
    rw [eqn,eqr,recEq hp n,Nat.pow_add]
    ac_rfl

theorem dfExact {p u : Nat} (prime : PrimeDivisor p) (op : p%2=1) (hp : 1<p)
    (o : u%2=1) : Exact p (ord p u) (df u) := by
  rw [← oddsEq o]
  exact oddsExact prime op hp _

def total (p : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => ord p x + total p xs

theorem valueExact {p b : Nat} {xs : List Nat}
    (prime : PrimeDivisor p) (op : p%2=1) (hp : 1<p) (ch : chain b xs) :
    Exact p (total p xs) (value xs) := by
  induction xs generalizing b with
  | nil => exact ⟨1,rfl,Nat.coprime_one_right _⟩
  | cons x xs ih =>
    obtain ⟨_,px,_,tail⟩ := ch
    exact (dfExact prime op hp px).mul (ih tail)

theorem totalCompare {p q : Nat} (hq : 3 ≤ q) (hp : 1 < p) (xs : List Nat) :
    total p xs * ord q p ≤ total q xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,total.eq_2 q, Nat.add_mul]
    exact Nat.add_le_add (compare hq hp x) ih

end DoubleFactorial.Odd.Rank
#print axioms DoubleFactorial.Odd.Rank.valueExact

