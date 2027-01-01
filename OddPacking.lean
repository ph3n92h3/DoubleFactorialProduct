import OddRough

/-! A lower bound for every integer retaining the small prime powers of
    a product of odd double factorials. No estimates for primes are used. -/
namespace DoubleFactorial.Odd.Lucas
open Rank Uniform

private def Packed (P g w : Nat) : Prop :=
  g%2=1 ∧ ∀ q, 1<q → PrimeDivisor q → q%2=1 →
    ∃ e, Exact q e g ∧ (0<e → q≤P) ∧ q^e ∣ w

private theorem Packed.mul {P a b c d : Nat} (x : Packed P a b) (y : Packed P c d) :
    Packed P (a*c) (b*d) := by
  refine ⟨by rw [Nat.mul_mod,x.1,y.1],?_⟩
  intro q h pr o
  obtain ⟨i,e,l,s⟩ := x.2 q h pr o
  obtain ⟨j,f,k,t⟩ := y.2 q h pr o
  exact ⟨i+j,e.mul f,by omega,by rw [Nat.pow_add]; exact Nat.mul_dvd_mul s t⟩

private theorem Packed.dvd {P g w F : Nat} (x : Packed P g w)
    (keep : Keeps (fun q => q≤P) w F) : g ∣ F := by
  apply dividesOfOrders x.1
  intro q h pr o
  obtain ⟨i,e,l,t⟩ := x.2 q h pr o
  refine ⟨i,e,?_⟩
  by_cases j : 0<i
  · exact keep q pr h o (l j) _ t
  rw [show i=0 by omega,Nat.pow_zero]
  exact Nat.one_dvd _

private theorem Packed.dfPow {P u v a : Nat} (ou : u%2=1) (ov : v%2=1) (l : v≤P)
    (size : ∀ q, 3≤q → a*ord q v≤ord q u) :
    Packed P (df v^a) (df u) := by
  refine ⟨?_,?_⟩
  · clear size
    induction a with
    | zero => rfl
    | succ a ih => rw [Nat.pow_succ,Nat.mul_mod,ih,parity _ (by omega),ov]
  intro q h pr o
  refine ⟨a*ord q v,(dfExact pr o h ov).pow _,?_,((dfExact pr o h ou).iff h).mpr (size q (by omega))⟩
  intro t
  apply Nat.le_of_not_gt
  intro bad
  rw [zero (by omega : v<q),Nat.mul_zero] at t
  omega

private theorem headPack {P u m r : Nat} (pos : 1<P) (op : P%2=1)
    (ou : u%2=1) (le : u≤m) (big : 2≤r) (fit : m^(3*P)≤df P^r) :
    ∃ g, Packed P g (df u) ∧ df u^2≤g^r := by
  by_cases l : u<P
  · refine ⟨df u,?_,Nat.pow_le_pow_right (DoubleFactorial.pos u) big⟩
    simpa only [Nat.pow_one] using (Packed.dfPow (a:=1) ou ou (Nat.le_of_lt l)
      (fun _ _ => by rw [Nat.one_mul]; exact Nat.le_refl _))
  let a := ord P u
  refine ⟨df P^a,Packed.dfPow ou op (Nat.le_refl _) (fun q h => compare h (by omega) u),?_⟩
  have count : u≤3*P*a := by
    have div := Nat.div_pos (Nat.le_of_not_gt l) (by omega : 0<P)
    have t : u/P+1≤3*a := by
      unfold a; rw [recEq (by omega : 1<P)]
      unfold half; omega
    have b := Nat.mul_le_mul_right P t
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3,Nat.mul_comm a P] at b
    have := (Nat.div_lt_iff_lt_mul (by omega : 0<P)).mp (Nat.lt_succ_self (u/P))
    rw [Nat.succ_mul] at this
    rw [Nat.mul_assoc]; omega
  have v := Nat.pow_le_pow_left (Nat.le_trans (Mass.single ou) (Nat.pow_le_pow_left le _)) 2
  rw [← Nat.pow_mul] at v
  apply Nat.le_trans v
  rw [Nat.pow_right_comm]
  apply Nat.le_trans _ (Nat.pow_le_pow_left fit a)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem listPack {P m r b : Nat} {ys : List Nat} (pos : 1<P) (op : P%2=1)
    (big : 2≤r) (fit : m^(3*P)≤df P^r) (ch : chain b ys) (l : b≤m) :
    ∃ g, Packed P g (value ys) ∧ value ys^2≤g^r := by
  induction ys generalizing b with
  | nil =>
    refine ⟨1,⟨rfl,?_⟩,by simp [value]⟩
    intro q _ _ _
    exact ⟨0,⟨1,by simp,by simp⟩,by omega,by simp⟩
  | cons x xs ih =>
    obtain ⟨_,o,le,t⟩ := ch
    obtain ⟨a,pa,h⟩ := headPack pos op o (Nat.le_trans le l) big fit
    obtain ⟨b,pb,k⟩ := ih t (Nat.le_trans le l)
    refine ⟨a*b,pa.mul pb,?_⟩
    change (df x*value xs)^2≤_
    rw [Nat.mul_pow,Nat.mul_pow]
    exact Nat.mul_le_mul h k

theorem costOfKeep {P m r F : Nat} {xs : List Nat} (pos : 1<P) (op : P%2=1)
    (big : 2≤r) (ch : chain m (m::xs)) (pf : 0<F)
    (keep : Keeps (fun q => q≤P) (value (m::xs)) F) (low : F^r<value (m::xs)^2) :
    df P^r<m^(3*P) := by
  apply Nat.lt_of_not_ge
  intro fit
  obtain ⟨g,pg,h⟩ := listPack pos op big fit ch (Nat.le_refl _)
  exact Nat.not_le_of_lt low (Nat.le_trans h (Nat.pow_le_pow_left (Nat.le_of_dvd pf (pg.dvd keep)) _))

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.costOfKeep
