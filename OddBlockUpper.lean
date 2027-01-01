import Reduction

namespace DoubleFactorial.Odd

theorem upperBlock {b c d : Nat} (h : b+2*d ≤ c) : block b d ≤ c^d := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    rw [block, Nat.pow_succ, Nat.mul_comm _ c]
    exact Nat.mul_le_mul h (ih (by omega))

end DoubleFactorial.Odd
