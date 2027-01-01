import AllSolutions
import FullCoverage
import HeightLength
import HeightCap
import PriceBands
import OddIndexSupport
import OddCoarse
import OddFiveAll
import OddClassCap

/-! The finite cover and the length estimate are proved internally.
    Only the support and endpoint bounds in the remaining branch are open. -/
namespace DoubleFactorial
namespace Odd

def EndpointBounds (c d m : Nat) : Prop :=
  c.log2 < (if d=2 then 313146 else 164402) ∧
  ∀ row ∈ (if d=2 then pairFloors else tripleFloors), row.1≤c.log2 → row.2≤m

theorem endpointsOfPrice {m c d : Nat} (lo : 7≤m) (sm : m<100000)
    (t : c.log2 ≤ Price.bound (decide (d=2)) (Price.cost (decide (d=2)) m m)) :
    EndpointBounds c d m := by
  have f := Price.weaken (Price.allBands (decide (d=2)) lo sm) (Nat.le_refl _) t
  simpa only [Price.Fits,decide_eq_true_eq, EndpointBounds] using f

/-- Only the heights in the compact range still need their sharper prices. -/
def EndpointEstimate : Prop :=
  ∀ b d m xs, Represents b d (m::xs) → 65536≤b+2*d → 7≤m → m<100000 →
    EndpointBounds (b+2*d) d m

theorem estimateOfDistance (height : DistanceHeight) (ends : EndpointEstimate) :
    AnalyticEstimate := by
  intro b d m xs rep lg hm
  have small := indexOfDistance height rep
  exact ⟨small,lengthBound rep lg small,ends b d m xs rep lg hm small⟩

/-- No need to bound the length or assume coverage. -/
theorem noCoveredHeight {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (lg : 65536≤b+2*d) (hm : 7≤m) (small : m<100000)
    (endpoint : EndpointBounds (b+2*d) d m) : False :=
  impossibleOfHeight tableCoverage rep lg hm ⟨small,lengthBound rep lg small,endpoint⟩

theorem classificationIffEstimate : Classification ↔ AnalyticEstimate := by
  refine ⟨?_,classificationOfEstimate⟩
  intro classification b d m xs rep lg _
  obtain ⟨hb,hd⟩ := reduction.mp classification b d (m::xs) rep
  omega

/-- Both the analytic filter and the structural restrictions hold for a
    hypothetical exception. The adjacent position is chosen before D or y. -/
theorem remainingGrowth : Classification ↔
    ∀ b d m xs, Represents b d (m::xs) → df 13 ∣ value (m::xs) → 65536≤b+2*d →
      (m<100000 → ¬EndpointBounds (b+2*d) d m) →
      (65536≤m → 12*d≤m ∧ d≤2*(m.log2+1)) →
      (d=2 ∨ 65536≤m → ∃ i, 1≤i ∧ i<d ∧ ∀ D y, (b+2*i)*(b+2*i+2)=D*(y*y) →
        m*m < (1200*Cycle.widths m)*(1200*Cycle.widths m)*D) →
    (∃ i, 1≤i ∧ i<d ∧ ∀ D y, (b+2*i)*(b+2*i+2)=D*(y*y) →
        m^8<Uniform.constant d*D^7) → False := by
  constructor
  · intro cls b d m xs rep _ lg
    obtain ⟨hb,hd⟩ := reduction.mp cls b d (m::xs) rep
    omega
  intro exclude
  apply classificationOfEstimate
  intro b d m xs rep lg seven
  have sol := (cancel _ _ _).mpr ⟨d,rfl,rep⟩
  have dv := necessaryThirteen sol (by rintro ⟨z,_⟩; omega)
  apply False.elim
  apply exclude b d m xs rep _ lg (noCoveredHeight rep lg seven)
    (fun h => ⟨(Uniform.shortBlock rep h).1,twiceLog rep h⟩) (Uniform.nearQuadratic rep)
    (Uniform.growthWitness rep)
  exact dv

theorem allOfEstimate (analytic : AnalyticEstimate)
    {c b : Nat} {xs : List Nat} (hb : 3≤b) (pb : b%2=1)
    (pc : c%2=1) (ne : xs≠[]) (ch : chain b xs) :
    df c = df b * value xs ↔ Families c b xs :=
  allConditional analytic tableCoverage hb pb pc ne ch

end Odd

theorem twoOfEstimate (even : HickersonBound) (analytic : Odd.AnalyticEstimate)
    {a b c : Nat} (ord : a≤b) : df c = df a * df b ↔ Families a b c :=
  twoConditional even analytic Odd.tableCoverage ord

end DoubleFactorial
#print axioms DoubleFactorial.Odd.endpointsOfPrice
#print axioms DoubleFactorial.Odd.estimateOfDistance
#print axioms DoubleFactorial.Odd.noCoveredHeight
#print axioms DoubleFactorial.Odd.remainingGrowth
#print axioms DoubleFactorial.Odd.allOfEstimate
#print axioms DoubleFactorial.twoOfEstimate
