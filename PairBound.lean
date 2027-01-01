import OddSlots

namespace DoubleFactorial.Odd

/-- A coarse integral consequence of the distance-two estimate. R only
    needs to be a common multiple of the prime factors of the pair. -/
def PairBound : Prop :=
  ∀ a R : Nat, a%2=1 → 0<R →
    (∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ a*(a+2) → p ∣ R) →
      a*(a+2)≤2^128*R^11

end DoubleFactorial.Odd
