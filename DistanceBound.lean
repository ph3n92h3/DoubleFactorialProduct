import OddSlots

namespace DoubleFactorial.Odd

/-- The rough height estimate, expressed by a single integer inequality
    for either of the two gaps. No endpoint or support cutoff occurs. -/
def DistanceHeight : Prop :=
  ∀ A B C R : Nat, (A=2 ∨ A=4) → B%2=1 → C=B+A → 0<R →
    (∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ B*C → p ∣ R) →
    C^100 ≤ 2^6400*R^229

end DoubleFactorial.Odd
