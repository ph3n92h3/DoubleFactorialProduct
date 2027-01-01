import Solution
import Hickerson.Conclusions

/-!
Type-check the factorial conversion against the upstream definition of S.
The separate bridge applies this adapter to the fully assembled theorem.
-/

namespace DoubleFactorial

private theorem fact_eq_factorial : fact = Nat.factorial := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, Nat.factorial_succ, ih]

theorem ofHickersonMaximum (h : ∀ s ∈ Hickerson.S, s.fst ≤ 16) : HickersonBound := by
  intro n b xs eqn sorted gap large
  rw [fact_eq_factorial] at eqn
  exact h (n, b :: xs)
    ⟨eqn, sorted, by simpa using gap, large⟩

theorem ofHickersonClassification (h : Hickerson.Classification) : HickersonBound :=
  ofHickersonMaximum (Hickerson.maximal_solution h).2

end DoubleFactorial

#print axioms DoubleFactorial.ofHickersonClassification
