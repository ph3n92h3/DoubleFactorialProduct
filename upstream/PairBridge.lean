import OddCoarse
import OddFiveAll
import OddClassCap
import upstream.GainAdapter
import upstream.DeepAdapter
import Hickerson.External
import Hickerson.PointGlobal

/-! The analytic branch only. This is the same application as
    Hickerson.Final.pair and does not import the enumeration of factorial identities. -/
namespace DoubleFactorial.Odd

theorem pairInequality : Hickerson.PairEstimate :=
  Hickerson.Point.pairEstimate Hickerson.cyclicHeight

theorem fromPair : PairBound := ofPairEstimate pairInequality

theorem absoluteIndexBound {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) : m<16*3^64 :=
  Uniform.coarseBound fromPair rep

theorem absolutePairBound {b m : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) : m<16*3^32 :=
  Uniform.coarsePair fromPair rep

theorem absoluteNotDeep {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) : ¬Deep (value (m::xs)) :=
  Five.allLengths primeWindow (blockOfPair pairInequality) rep

theorem absoluteNoFive {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) : ¬df m^5 ∣ value (m::xs) :=
  fun dv => absoluteNotDeep rep (deepOfHeads rep dv)

theorem absoluteHigher {b d m p : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (pr : PrimeDivisor p) (op : p%2=1)
    (l : 1<p) (dv : p^5 ∣ value (m::xs)) :
    ∃ q, PrimeDivisor q ∧ p<q ∧ q%2=1 ∧ q ∣ value (m::xs) ∧ ¬ q^5 ∣ value (m::xs) :=
  Five.higher primeWindow (blockOfPair pairInequality) rep pr op l dv

theorem absolutePell {b m n u : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (dv : df 13 ∣ value (m::xs))
    (ex : Uniform.Expansion (b+3) u n) (big : 1<n) :
    n≤69 ∧ Lucas.Shape n ∧ Lucas.Test n (b+2) 2 (m::xs) ∧ Lucas.Test n (b+4) 2 (m::xs) :=
  by
    obtain ⟨i,l,h,key⟩ := Lucas.boundedBlock fromPair rep
    rw [show i=1 by omega] at key
    have k := key u n ex
    exact ⟨k.1,k.2.1,Lucas.fullPair fromPair rep dv ex big⟩

theorem absoluteBlock {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) :
    ∃ i, 1 ≤ i ∧ i < d ∧ ∀ u n, Uniform.Expansion (b+2*i+1) u n →
      n≤69 ∧ Lucas.Shape n ∧ (1<n → Lucas.Pass n (b+2*i) d (m::xs)) :=
  Lucas.boundedBlock fromPair rep

theorem absoluteSquarePair {b m D y : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (eq : value (m::xs)=D*(y*y)) :
    m*m < 2484*2484*D :=
  Lucas.squarePair fromPair rep eq

theorem absoluteSquareBlock {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) :
    ∃ i, 1 ≤ i ∧ i < d ∧ ∀ D y, (b+2*i)*(b+2*i+2)=D*(y*y) →
      m*m < (1242*d+4)*(1242*d+4)*D :=
  Lucas.squareBlock fromPair rep

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.pairInequality
#print axioms DoubleFactorial.Odd.absoluteIndexBound
#print axioms DoubleFactorial.Odd.absolutePairBound
#print axioms DoubleFactorial.Odd.absoluteNotDeep
#print axioms DoubleFactorial.Odd.absoluteNoFive
#print axioms DoubleFactorial.Odd.absoluteHigher
#print axioms DoubleFactorial.Odd.absolutePell
#print axioms DoubleFactorial.Odd.absoluteBlock
#print axioms DoubleFactorial.Odd.absoluteSquarePair
#print axioms DoubleFactorial.Odd.absoluteSquareBlock
