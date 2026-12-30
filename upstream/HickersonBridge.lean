import Solution
import Hickerson.Final

/-!
Optional adapter for the separately built hickerson-lean proof. This file is
outside the default Lake build, which has no Mathlib dependency.
-/

namespace DoubleFactorial

private theorem fact_eq_factorial : fact = Nat.factorial := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, Nat.factorial_succ, ih]

theorem fromHickerson : HickersonBound := by
  intro n b xs eqn sorted gap large
  rw [fact_eq_factorial] at eqn
  exact Hickerson.Final.maximal_solution.2 (n, b :: xs)
    ⟨eqn, sorted, by simpa using gap, large⟩

theorem noEvenLongBlocks : NoLongBlocks 0 := evenCase fromHickerson

end DoubleFactorial

#print axioms DoubleFactorial.noEvenLongBlocks
