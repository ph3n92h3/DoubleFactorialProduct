import OddStructure

/-! An elementary Chebyshev quotient for sharpening the size of a common
    multiple of the primes. Only natural-number arithmetic is used. -/
namespace DoubleFactorial.Odd.Primorial
open Rank

private theorem layerFact {p : Nat} (prime : PrimeDivisor p) (n : Nat) :
    ∃ r, fact n=p^(n/p)*fact (n/p)*r ∧ p.Coprime r := by
  have pp := prime.1
  induction n with
  | zero => exact ⟨1,by simp [fact],Nat.coprime_one_right _⟩
  | succ n ih =>
    obtain ⟨r,e,co⟩ := ih
    rw [fact,e]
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
        rw [a,b,h,Nat.pow_succ,fact]
        exact ⟨r,by ac_rfl,co⟩
    have same : (n+1)/p=n/p := by
      have z := Nat.div_mul_le_self (n+1) p
      have neq : (n+1)/p*p ≠ n+1 := by
        intro e
        exact d ⟨(n+1)/p,by rw [Nat.mul_comm,e]⟩
      exact Nat.le_antisymm ((Nat.le_div_iff_mul_le pp).mpr (by omega))
        (Nat.div_le_div_right (by omega))
    rw [same]
    exact ⟨(n+1)*r,by ac_rfl,((prime.2 _).resolve_left d).mul_right co⟩

def order (p n : Nat) : Nat :=
  if _ : 1<p ∧ p≤n then n/p+order p (n/p) else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

private theorem recOrd {p : Nat} (hp : 1<p) (n : Nat) :
    order p n=n/p+order p (n/p) := by
  rw [order]
  split
  · rfl
  rw [Nat.div_eq_of_lt (by omega : n<p),order,dite_eq_right (by omega)]

theorem factorialExact {p : Nat} (hp : 1<p) (pr : PrimeDivisor p) (n : Nat) :
    Exact p (order p n) (fact n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      rw [order,dite_eq_right (by omega)]
      exact ⟨1,rfl,Nat.coprime_one_right _⟩
    obtain ⟨r,e,c⟩ := layerFact pr n
    obtain ⟨s,g,d⟩ := ih (n/p) (Nat.div_lt_self (by omega) hp)
    exact ⟨s*r,by rw [e,g,recOrd hp n,Nat.pow_add]; ac_rfl,d.mul_right c⟩

def num (n : Nat) := fact n*fact (n/30)
def den (n : Nat) := fact (n/2)*fact (n/3)*fact (n/5)
def top (p n : Nat) := order p n+order p (n/30)
def base (p n : Nat) := order p (n/2)+order p (n/3)+order p (n/5)

private theorem diff {p : Nat} (hp : 1<p) (n : Nat) :
    base p n≤top p n ∧ (n/6<p → p≤n → base p n<top p n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      have h : order p 0=0 := by rw [order,dite_eq_right (by omega)]
      simp only [base,top,Nat.zero_div,h]
      omega
    have prev := (ih (n/p) (Nat.div_lt_self (by omega) hp)).1
    unfold base top at prev ⊢
    rw [recOrd hp (n/2),recOrd hp (n/3),recOrd hp (n/5),recOrd hp n,recOrd hp (n/30)]
    have swap (j : Nat) : n/j/p=n/p/j := by
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm p j]
    rw [swap 2,swap 3,swap 5,swap 30]
    have a : ∀ t : Nat, t/2+t/3+t/5≤t+t/30 := by intro t; omega
    have b := a (n/p)
    constructor
    · omega
    intro lo hi
    have l := Nat.div_pos hi (by omega)
    have h : n/p<6 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; omega)
    have strict : n/p/2+n/p/3+n/p/5 < n/p := by
      by_cases five : n/p=5
      · rw [five]; decide
      by_cases small : n/p≤2 <;> omega
    omega

private theorem positive (n : Nat) : 0<fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega : 0<n+1) ih

theorem quotient (n : Nat) :
    ∃ R, 0<R ∧ num n=den n*R ∧ ∀ q, 1<q → PrimeDivisor q → n/6<q → q≤n → q ∣ R := by
  have ex {q} (l : 1<q) (p : PrimeDivisor q) :
      Exact q (top q n) (num n) ∧ Exact q (base q n) (den n) :=
    ⟨(factorialExact l p _).mul (factorialExact l p _),
      ((factorialExact l p _).mul (factorialExact l p _)).mul (factorialExact l p _)⟩
  have d : den n ∣ num n := by
    apply dividesOfAllOrders (Nat.mul_pos (Nat.mul_pos (positive _) (positive _)) (positive _))
    intro q h pr _
    have v := ex h pr
    exact ⟨_,v.2,(v.1.iff h).mpr (diff h n).1⟩
  obtain ⟨R,eq⟩ := d
  have p : 0<num n := Nat.mul_pos (positive _) (positive _)
  have pr : 0<R := by
    by_cases z : R=0
    · rw [z,Nat.mul_zero] at eq; omega
    omega
  refine ⟨R,pr,eq,?_⟩
  intro q l qr lo hi
  apply (qr.2 _).resolve_right
  intro c
  have v := ex l qr
  have d := (v.1.iff l).mpr (show base q n+1≤top q n from (diff l n).2 lo hi)
  rw [eq] at d
  exact Nat.not_succ_le_self _ ((v.2.iff l).mp ((c.pow_left _).dvd_of_dvd_mul_right d))

end DoubleFactorial.Odd.Primorial
