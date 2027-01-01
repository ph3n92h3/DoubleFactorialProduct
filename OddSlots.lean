import Even
import OddGap

namespace DoubleFactorial.Odd

private theorem front (b d : Nat) : block b (d+1) = (b+2)*block (b+2) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [block, ih, Nat.mul_left_comm]
    congr 1
    rw [block.eq_2 (b+2) d]
    rw [show b+2*(d+1+1) = b+2+2*(d+1) by omega]

private theorem termDiv {b d j : Nat} (hj : j < d) : (b+2*(j+1)) ∣ block b d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [block]
    by_cases e : j = d
    · subst j; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

/-- Subtract the estimates for the prefix and suffix of equal length.
    This proof of the factorial loss needs no valuation library. -/
theorem overlap {q : Nat} (two : q.Coprime 2) (b m d : Nat)
    (h : ∀ j, j < d+1 → q*(b+2*(j+1)) ∣ m*block b (d+1)) :
    q ∣ m*fact d := by
  induction d generalizing b m with
  | zero =>
    have t := h 0 (by decide)
    change q*(b+2) ∣ m*((b+2)*1) at t
    rw [Nat.mul_one] at t
    rw [fact, Nat.mul_one]
    exact Nat.dvd_of_mul_dvd_mul_right (by omega) t
  | succ d ih =>
    have left := ih b (m*(b+2*(d+1+1))) (by
      intro j hj
      rw [Nat.mul_assoc]
      have t := h j (by omega)
      rw [block] at t
      exact t)
    have right := ih (b+2) (m*(b+2)) (by
      intro j hj
      rw [Nat.mul_assoc, ← front, show b+2+2*(j+1)=b+2*(j+1+1) by omega]
      exact h (j+1) (by omega))
    have t := Nat.dvd_sub left right
    rw [← Nat.sub_mul, ← Nat.mul_sub, show b+2*(d+1+1)-(b+2)=2*(d+1) by omega,
      Nat.mul_left_comm m 2, Nat.mul_assoc 2, Nat.mul_assoc m, ← fact] at t
    exact two.dvd_of_dvd_mul_left t

/-- The elementary property of a prime used by the extraction argument. -/
def PrimeDivisor (p : Nat) := 0 < p ∧ ∀ x, p ∣ x ∨ p.Coprime x

private theorem strip {p k e x y : Nat} (hp : PrimeDivisor p)
    (h : p^(k+e) ∣ x*y) (miss : ¬ p^e ∣ x) : p^(k+1) ∣ y := by
  induction e generalizing x with
  | zero => simp at miss
  | succ e ih =>
    rcases hp.2 x with ⟨z,rfl⟩ | cop
    · rw [Nat.add_succ, Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc p] at h
      apply ih (Nat.dvd_of_mul_dvd_mul_left hp.1 h)
      intro hz
      apply miss
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) hz
    · exact Nat.dvd_trans (Nat.pow_dvd_pow p (show k+1 ≤ k+(e+1) by omega))
        ((cop.pow_left _).dvd_of_dvd_mul_left h)

def Required (w d q : Nat) : Prop :=
  ∃ p k e : Nat, PrimeDivisor p ∧ p.Coprime 2 ∧ q = p^e ∧
    p^(k+e) ∣ w ∧ ¬ p^(k+1) ∣ fact (d-1)

theorem slot {b d D q : Nat} (hd : 1 ≤ d) (bound : d ≤ D)
    (req : Required (block b d) d q) : OddGap.Slot (b+2*d) D q := by
  obtain ⟨p,k,e,hp,two,rfl,h,miss⟩ := req
  cases d with
  | zero => omega
  | succ d =>
    apply Classical.byContradiction
    intro none
    apply miss
    change p^(k+1) ∣ fact d
    rw [← Nat.one_mul (fact d)]
    apply overlap (two.pow_left _) b
    intro j hj
    rw [Nat.one_mul]
    have no : ¬ p^e ∣ b+2*(j+1) := by
      intro yes
      apply none
      refine ⟨d-j, by omega, ?_⟩
      rw [show ((b+2*(d+1) : Nat) : Int) - 2*↑(d-j) = ↑(b+2*(j+1) : Nat) by omega]
      exact Int.ofNat_dvd.mpr yes
    obtain ⟨y,hy⟩ := termDiv (b:=b) hj
    rw [hy] at h ⊢
    rw [Nat.mul_comm (p^(k+1))]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (strip hp h no)

theorem requiredBound {b d q : Nat} (hd : 1 ≤ d) (req : Required (block b d) d q) :
    q ≤ b+2*d := by
  obtain ⟨r,hr,div⟩ := slot hd (Nat.le_refl d) req
  have dv : q ∣ b+2*d-2*r := by
    apply Int.ofNat_dvd.mp
    rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    exact div
  exact Nat.le_trans (Nat.le_of_dvd (by omega) dv) (by omega)

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.slot
