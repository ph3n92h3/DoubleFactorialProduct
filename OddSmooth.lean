import OddDivisibility
import OddOrders

/-! Structural classification with no enumeration of endpoints, factor lists or residue tables. -/
namespace DoubleFactorial.Odd
open Orders

theorem divisorOfPower {x p n : Nat} (hp : PrimeDivisor p)
    (hd : x ∣ p^n) : ∃ i : Nat, x = p^i := by
  induction n generalizing x with
  | zero => exact ⟨0,Nat.dvd_one.mp hd⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at hd
    rcases hp.2 x with ⟨z,rfl⟩ | co
    · obtain ⟨i,rfl⟩ := ih (Nat.dvd_of_mul_dvd_mul_left hp.1 hd)
      exact ⟨i+1, by rw [Nat.pow_succ,Nat.mul_comm]⟩
    · exact ih (co.symm.dvd_of_dvd_mul_left hd)

private theorem smooth {xs : List Nat} (ch : chain 5 xs) : value xs ∣ 15^xs.length := by
  suffices ∀ {b : Nat} {ys : List Nat}, b ≤ 5 → chain b ys → value ys ∣ 15^ys.length from
    this (Nat.le_refl _) ch
  intro b ys hb h
  induction ys generalizing b with
  | nil => exact Nat.dvd_refl _
  | cons y ys ih =>
    obtain ⟨hy,py,yb,t⟩ := h
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_dvd_mul (nested py (by decide : 5%2=1) (by omega)) (ih (by omega) t)

theorem support {x n : Nat} (big : 1 < x) (h : x ∣ 15^n) : 3 ∣ x ∨ 5 ∣ x := by
  rcases three.2 x with d|p
  · exact Or.inl d
  rcases five.2 x with d|q
  · exact Or.inr d
  have r : x.Coprime 15 := p.symm.mul_right q.symm
  have := (r.pow_right n).eq_one_of_dvd h
  omega

theorem pure {x n p q : Nat} (hp : PrimeDivisor p) (hq : PrimeDivisor q)
    (e : p*q=15) (h : x ∣ 15^n) (no : ¬ q ∣ x) : ∃ i : Nat, x = p^i := by
  rw [← e, Nat.mul_pow] at h
  have co := (hq.2 x).resolve_left no
  exact divisorOfPower hp ((co.symm.pow_right _).dvd_of_dvd_mul_right h)

private theorem neighbors {u v n : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v)
    (diff : u = v+2 ∨ v = u+2) (du : u ∣ 15^n) (dv : v ∣ 15^n)
    (d3 : 3 ∣ u) (d5 : 5 ∣ v) : u = 27 ∧ v = 25 := by
  obtain ⟨x,rfl⟩ := pure three five rfl du (by omega)
  obtain ⟨y,rfl⟩ := pure five three rfl dv (by omega)
  have hx : 2 ≤ x := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (by decide : 3>0) (show x≤1 by omega)
    omega
  have hy : 1 ≤ y := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (by decide : 5>0) (show y≤0 by omega)
    omega
  rcases diff with a|a
  · exact largerThree hy a
  · exact False.elim (notLargerFive hx a)

theorem pairOfDivisors {c n : Nat} (hc : 7 ≤ c) (div : c*(c-2) ∣ 15^n) :
    c = 27 := by
  have u := Nat.dvd_trans (Nat.dvd_mul_right _ _) div
  have v := Nat.dvd_trans (Nat.dvd_mul_left _ _) div
  rcases support (by omega) u with p|p <;> rcases support (by omega) v with q|q
  · omega
  · exact (neighbors (by omega) (by omega) (by omega) u v p q).1
  · have := neighbors (by omega) (by omega) (by omega) v u q p
    omega
  · omega

private theorem peelFive {xs : List Nat} (ch : chain 5 xs) (d : 5 ∣ value xs) :
    ∃ ys, xs = 5::ys ∧ chain 5 ys := by
  cases xs with
  | nil => have := Nat.dvd_one.mp d; omega
  | cons x xs =>
    obtain ⟨h,p,le,t⟩ := ch
    have c : chain x (x::xs) := ⟨h,p,Nat.le_refl _,t⟩
    have := (forced c (by decide : 3%2=1) (by decide) (by decide) d).1
    have e : x=5 := by omega
    subst x
    exact ⟨xs,rfl,t⟩

private theorem uniqueSmooth {xs : List Nat} (ch : chain 5 xs) (e : value xs = 675) :
    xs = [5,5,3] := by
  obtain ⟨ys,rfl,ty⟩ := peelFive ch (by omega)
  change 15 * value ys = 675 at e
  obtain ⟨zs,rfl,tz⟩ := peelFive ty (by omega)
  change 15 * (15 * value zs) = 675 at e
  cases zs with
  | nil => change 15*(15*1)=675 at e; omega
  | cons x xs =>
    obtain ⟨hx,_,_,t⟩ := tz
    change 15 * (15 * (df x * value xs)) = 675 at e
    have := lower x
    have := Nat.le_mul_of_pos_right (df x) (positive xs)
    have eq : x=3 := by omega
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have := t.1
      have := lower y
      have := Nat.le_mul_of_pos_right (df y) (positive ys)
      change 15 * (15 * (3 * (df y * value ys))) = 675 at e
      omega

/-- A second pair in a longer block would force two distinct endpoints to equal 27. -/
theorem classifySmooth {c b : Nat} {xs : List Nat} (ch : chain 5 xs) :
    Solution c b xs ↔ c = 27 ∧ b = 23 ∧ xs = [5,5,3] := by
  constructor
  · intro sol
    obtain ⟨d,h,rep⟩ := (cancel _ _ _).mp sol
    obtain ⟨hb,_,hd,_,_,e⟩ := rep
    have div := smooth ch
    rw [← e] at div
    have ends : ∀ i, 2 ≤ i → block b i ∣ 15^xs.length → b+2*i=27 := by
      intro i hi t
      apply pairOfDivisors (n:=xs.length) (by omega)
      apply Nat.dvd_trans _ t
      conv => rhs; rw [show i=i-2+1+1 by omega,block,block]
      rw [show b+2*(i-2+1+1)=b+2*i by omega,show b+2*(i-2+1)=b+2*i-2 by omega,
        ← Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    have hc := ends d hd div
    have two : d=2 := by
      by_cases t : 3 ≤ d
      · have prev : block b (d-1) ∣ block b d := by
          conv => rhs; rw [show d=d-1+1 by omega,block]
          exact Nat.dvd_mul_left _ _
        have := ends (d-1) (by omega) (Nat.dvd_trans prev div)
        omega
      omega
    have hb' : b=23 := by omega
    subst b d
    exact ⟨by omega,rfl,uniqueSmooth ch (e.symm.trans (by decide +kernel))⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact example27

/-- Equivalent support formulation, with no index bounds. -/
theorem classifyAwaySeven {c b : Nat} {xs : List Nat} (h : ¬ 7 ∣ value xs) :
    Solution c b xs ↔ c = 27 ∧ b = 23 ∧ xs = [5,5,3] := by
  constructor
  · intro sol
    have ch := sol.2.2.2.2.2.1
    cases xs with
    | nil => exact False.elim (sol.2.2.2.2.1 rfl)
    | cons x xs =>
      obtain ⟨hx,px,_,t⟩ := ch
      have small : x < 7 := by
        apply Nat.lt_of_not_ge
        intro ge
        exact h (Nat.dvd_mul_right_of_dvd (element (by decide) px ge) _)
      exact (classifySmooth (xs:=x::xs) ⟨hx,px,by omega,t⟩).mp sol
  · rintro ⟨rfl,rfl,rfl⟩
    exact example27

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.classifySmooth
#print axioms DoubleFactorial.Odd.classifyAwaySeven
