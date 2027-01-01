import upstream.HickersonAdapter
import upstream.PairBridge
import CertifiedSolutions
import upstream.JuFinish
import Hickerson.Final

/-! Combine the separate pair proof with the assembled factorial theorem.
    The sharp odd height estimate is still separate. -/
namespace DoubleFactorial

theorem fromHickerson : HickersonBound :=
  ofHickersonMaximum Hickerson.Final.maximal_solution.2

theorem noEvenLongBlocks : NoLongBlocks 0 := evenCase fromHickerson

theorem twoOfOddEstimate (analytic : Odd.AnalyticEstimate) {a b c : Nat} (ord : a≤b) :
    df c = df a * df b ↔ Families a b c := twoOfEstimate fromHickerson analytic ord

/-- All indices and their order are unrestricted apart from writing the smaller
    factor first. A counterexample has to live in the odd branch. -/
theorem twoResidual {a b c : ℕ} (ord : a ≤ b) (eq : df c = df a * df b)
    (bad : ¬Families a b c) :
    a%2=1 ∧ b%2=1 ∧ c%2=1 ∧ 256<a ∧ 65536≤c ∧ df 13 ∣ df a ∧
    ∃ d, c=b+2*d ∧ Odd.Represents b d [a] ∧ ¬Odd.HeightBounds c d a ∧
      a<16*3^64 ∧ (d=2 → a<16*3^32) := by
  have high : 256<a := Nat.lt_of_not_ge (fun h => bad ((twoSmall ord h).mp eq))
  obtain ⟨par,d,hd,ec,e⟩ := reduce (by omega) ord eq
  have long : 2≤d := by
    by_contra miss
    rw [show d=1 by omega] at ec e
    change df a=(b+2)*1 at e
    exact bad (.inr ⟨by omega,by omega,by omega⟩)
  have oa : a%2=1 := by
    by_contra ev
    exact noEvenLongBlocks a b d (by omega) ord (by omega) (by omega) long e
  have rep : Odd.Represents b d [a] := by
    refine ⟨by omega,by omega,long,by simp,⟨by omega,oa,ord,trivial⟩,?_⟩
    simpa [Odd.value] using e.symm
  have sol := (Odd.cancel c b [a]).mpr ⟨d,ec,rep⟩
  have large : 65536≤c := by
    by_contra sm
    have := ((Odd.classifySmall (by omega : c<65536)).mp sol).1
    omega
  have dv := Odd.necessaryThirteen sol (by rintro ⟨x,_⟩; omega)
  have cap : d=2 → a<16*3^32 := by
    intro t
    rw [t] at rep
    exact Odd.absolutePairBound rep
  refine ⟨oa,by omega,by omega,high,large,?_,d,ec,rep,?_,Odd.absoluteIndexBound rep,cap⟩
  · simpa [Odd.value] using dv
  rw [ec]
  exact Odd.impossibleOfHeight Odd.tableCoverage rep (by omega) (by omega)

/-- In particular one even index already suffices to close the equivalence. -/
theorem twoEven {a b c : ℕ} (ord : a ≤ b) (even : a%2=0 ∨ b%2=0 ∨ c%2=0) :
    df c = df a * df b ↔ Families a b c := by
  apply familiesIff ord
  intro ha eq
  obtain ⟨par,d,hd,ec,e⟩ := reduce ha ord eq
  have one : d=1 := by
    by_contra miss
    exact noEvenLongBlocks a b d ha ord (by omega) (by omega) (by omega) e
  rw [one] at ec e
  change df a=(b+2)*1 at e
  exact ⟨by omega,by omega⟩

theorem twoOfRows {r s : Odd.Ju.Row} (ok : Odd.Ju.valid r s=true)
    (spectral : Odd.Ju.SpectralRows r s) {a b c : ℕ} (ord : a ≤ b) :
    df c = df a * df b ↔ Families a b c :=
  twoOfOddEstimate (Odd.Ju.analyticOfRows ok spectral) ord

end DoubleFactorial

#print axioms DoubleFactorial.fromHickerson
#print axioms DoubleFactorial.noEvenLongBlocks
#print axioms DoubleFactorial.twoOfOddEstimate
#print axioms DoubleFactorial.twoEven
#print axioms DoubleFactorial.twoResidual
#print axioms DoubleFactorial.twoOfRows
