import JuCheck
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The specialization of the two degree-30 rows of Ju, equation (7.1).
    The two inequalities themselves are explicit hypotheses. -/
namespace DoubleFactorial.Odd.Ju
open Real
noncomputable section

def bits (p : ℕ) := log (p : ℝ) / log 2

def fee (A C : ℕ) (r : Row) : ℝ :=
  let j := if A*2^160≤C then 0 else if A*2^80≤C then 1 else 2
  ((r.fees[j]?.getD 0 : ℤ) : ℝ)

def cap (C : ℕ) : ℝ := if 2^162≤C then 840075 else 917711

def charges (r : Row) (B C : ℕ) : ℝ :=
  ∑ p ∈ (B*C).primeFactors,
    (r.get p (decide (p ∣ B)) ((B*C).factorization p) : ℝ)*bits p

def absentFee (r : Row) (w : ℕ) : ℝ :=
  (if 3 ∣ w then 0 else (r.absent.1 : ℝ)*bits 3) +
  (if 5 ∣ w then 0 else (r.absent.2 : ℝ)*bits 5)

/-- A row evaluated at A+B=C, with A=2 or 4 and B odd. Only the first
    three fee intervals can occur for C≥2^64. -/
def RowInequality (r : Row) (A B C : ℕ) : Prop :=
  (r.atTwo (if A=2 then 1 else 2) : ℝ) + charges r B C + absentFee r (B*C)
    ≤ fee A C r + (r.slope : ℝ)*bits C

def priceSum (w : ℕ) : ℝ :=
  ∑ p ∈ w.primeFactors, (penalty p (w.factorization p) : ℝ)*bits p

private theorem bits_nn {p : ℕ} (h : 1≤p) : 0≤bits p :=
  div_nonneg (log_nonneg (by exact_mod_cast h)) (log_nonneg (by norm_num))

private theorem feeBound {A B C : ℕ} (sm : A≤4) (r : Row) (spec : r.spec=true)
    (row : RowInequality r A B C) :
    (r.atTwo (if A=2 then 1 else 2) : ℝ) + charges r B C + 19511*bits C ≤ cap C := by
  simp only [Row.spec,Bool.and_eq_true,decide_eq_true_eq] at spec
  obtain ⟨⟨⟨⟨s,pr⟩,f⟩,a⟩,b⟩ := spec
  have n3 : 0≤(r.absent.1 : ℝ)*bits 3 :=
    mul_nonneg (by exact_mod_cast a) (bits_nn (by decide))
  have n5 : 0≤(r.absent.2 : ℝ)*bits 5 :=
    mul_nonneg (by exact_mod_cast b) (bits_nn (by decide))
  have nn : 0≤absentFee r (B*C) := by
    unfold absentFee
    split <;> split <;> linarith
  have cf : fee A C r≤cap C := by
    unfold fee cap
    dsimp only
    rw [f]
    by_cases top : 2^162≤C
    · have e : A*2^160≤C := by omega
      rw [ite_eq_left top,ite_eq_left e]
      norm_num
    rw [ite_eq_right top]
    split <;> try split
    all_goals norm_num
  unfold RowInequality at row
  rw [s] at row
  push_cast at row
  linarith only [cf,nn,row]

/-- The height inequality in Section 2 follows from the two evaluated
    spectral inequalities and the exact numerical comparison. -/
theorem heightOfRows {a b : Row} (ok : valid a b = true)
    {A B C : ℕ} (small : A=2 ∨ A=4)
    (left : RowInequality a A B C) (right : RowInequality b A B C) :
    39022*bits C ≤ 2*cap C + 41860 + priceSum (B*C) := by
  have pair : -priceSum (B*C) ≤ charges a B C + charges b B C := by
    unfold priceSum charges
    rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
    have h := entryBound ok p (decide (p ∣ B)) (pr.factorization_pos_of_dvd nz dv)
    have t := mul_le_mul_of_nonneg_right (Int.cast_le.mpr h : ((-penalty p
      ((B*C).factorization p) : ℤ) : ℝ) ≤ _) (bits_nn pr.one_le)
    push_cast at t
    rwa [add_mul,neg_mul] at t
  have two := atTwoBound ok (show (if A=2 then 1 else 2)=1 ∨
      (if A=2 then 1 else 2)=2 by split <;> simp)
  have t := (Int.cast_le (R:=ℝ)).mpr two
  push_cast at t
  have le : A≤4 := by omega
  have h := feeBound le a (rowSpecs ok).1 left
  have j := feeBound le b (rowSpecs ok).2 right
  linarith only [t,pair,h,j]

end
end DoubleFactorial.Odd.Ju
#print axioms DoubleFactorial.Odd.Ju.heightOfRows
