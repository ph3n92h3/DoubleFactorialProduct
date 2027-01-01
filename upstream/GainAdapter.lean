import PairBound
import Hickerson.AnalyticDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A second use of the upstream theorem, for odd products of arbitrary
    length. Only the distance-two specialization is used. -/
namespace DoubleFactorial.Odd
open Real

private theorem costBound (k : ℕ) : Hickerson.E k ≤ 736/1000 := by
  have h : Hickerson.cost k ≤ 736 := by
    unfold Hickerson.cost
    split <;> decide
  unfold Hickerson.E
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast h

private theorem supportBound {w R : ℕ} (hr : 0<R)
    (sub : w.primeFactors ⊆ R.primeFactors) :
    Hickerson.V w ≤ (736/1000)*log R := by
  have nn {p : ℕ} (hp : p.Prime) : 0 ≤ log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have logs : ∑ p ∈ R.primeFactors, (R.factorization p : ℝ)*log p = log R :=
    (Real.log_nat_eq_sum_factorization R).symm
  rw [← logs, Finset.mul_sum]
  apply le_trans (b := ∑ p ∈ w.primeFactors, (736/1000 : ℝ)*((R.factorization p : ℝ)*log p))
  · apply Finset.sum_le_sum
    intro p hp
    have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (sub hp)
    have ge : (1 : ℝ) ≤ R.factorization p := by
      exact_mod_cast (show 1≤R.factorization p from pr.factorization_pos_of_dvd hr.ne' dv)
    exact le_trans (mul_le_mul_of_nonneg_right (costBound _) (nn pr))
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (nn pr) ge) (by norm_num))
  apply Finset.sum_le_sum_of_subset_of_nonneg sub
  intro p hp _
  exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (nn (Nat.mem_primeFactors.mp hp).1))

theorem ofPairEstimate (estimate : Hickerson.PairEstimate) : PairBound := by
  intro a R oa hr cover
  have ha : 0<a := by omega
  have hc : 0<a+2 := by omega
  have co : a.Coprime (a+2) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ⟨a/2,by omega⟩
  have adj : Nat.dist a (a+2)=2 := by unfold Nat.dist; omega
  have est := estimate a (a+2) ha hc co (by omega) (by omega)
  have small : (a*(a+2)).primeFactors ⊆ R.primeFactors := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have op : p%2=1 := by
      have ow : a*(a+2)%2=1 := by rw [Nat.mul_mod,oa,show (a+2)%2=1 by omega]
      have : ¬2 ∣ p := fun h => (show ¬2 ∣ a*(a+2) by omega) (Nat.dvd_trans h dv)
      omega
    have prime : PrimeDivisor p :=
      ⟨pr.pos,fun n => or_iff_not_imp_left.mpr (fun h => pr.coprime_iff_not_dvd.mpr h)⟩
    exact Nat.mem_primeFactors.mpr ⟨pr,cover _ prime pr.one_lt op dv,hr.ne'⟩
  have h := supportBound hr small
  have hr0 : 0≤log (R:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤R from hr))
  have lt : log (↑(a*(a+2)) : ℝ) < log (↑(2^128*R^11 : ℕ) : ℝ) := by
    rw [Nat.cast_mul (2^128),Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity)
      (by positivity),log_pow,log_pow]
    push_cast
    push_cast at est
    linarith only [est,h,hr0,Real.log_two_gt_d9]
  have g := (Real.log_lt_log_iff (by positivity) (by positivity)).mp lt
  exact Nat.le_of_lt (by exact_mod_cast g)

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.ofPairEstimate
