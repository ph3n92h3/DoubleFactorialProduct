import OddFiveBlock
import Mathlib.NumberTheory.Bertrand
import Hickerson.AnalyticDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A separate application of the upstream weighted inequality. -/
namespace DoubleFactorial.Odd
open Real

private theorem highCost {k : ℕ} (lo : 5≤k) : Hickerson.E k ≤ 270/1000 := by
  have h : Hickerson.cost k ≤ 270 := by
    unfold Hickerson.cost
    split <;> first | decide | omega
  unfold Hickerson.E
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast h

private theorem nonnegative {p : ℕ} (pr : p.Prime) : 0 ≤ log (p:ℝ) :=
  log_nonneg (by exact_mod_cast pr.one_le)

private theorem naturalLogs (R : ℕ) :
    ∑ p ∈ R.primeFactors, (R.factorization p : ℝ)*log p = log R :=
  (Real.log_nat_eq_sum_factorization R).symm

private theorem costBound (k : ℕ) : Hickerson.E k ≤ 736/1000 := by
  have h : Hickerson.cost k ≤ 736 := by
    unfold Hickerson.cost
    split <;> decide
  unfold Hickerson.E
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast h

private theorem subLogs (w R : ℕ) :
    ∑ p ∈ w.primeFactors, (R.factorization p : ℝ)*log p ≤ log R := by
  rw [←naturalLogs R]
  calc
    _ ≤ ∑ p ∈ w.primeFactors ∪ R.primeFactors, (R.factorization p : ℝ)*log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p hp h
      have e := (Finset.mem_union.mp hp).resolve_left h
      exact mul_nonneg (Nat.cast_nonneg _) (nonnegative (Nat.mem_primeFactors.mp e).1)
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro p hp h
      have z : R.factorization p = 0 := by
        by_contra f
        exact h (by simpa using (Finsupp.mem_support_iff.mpr f : p ∈ R.factorization.support))
      simp [z]

private theorem fees {w S : ℕ}
    (orders : ∀ p ∈ w.primeFactors, 5≤w.factorization p ∨ 1≤S.factorization p) :
    Hickerson.V w ≤ (54/1000)*log w + (682/1000)*log S ∧
    ∀ R : ℕ, w.primeFactors ⊆ R.primeFactors →
      Hickerson.V w ≤ (270/1000)*log R + (466/1000)*log S := by
  have aux (p : ℕ) (hp : p ∈ w.primeFactors) :
      Hickerson.E (w.factorization p) ≤ 54/1000*(w.factorization p:ℝ)+682/1000*(S.factorization p:ℝ) ∧
      Hickerson.E (w.factorization p) ≤ 270/1000+466/1000*(S.factorization p:ℝ) := by
    rcases orders p hp with k | k
    · have t : (5:ℝ)≤w.factorization p := by exact_mod_cast k
      constructor <;> linarith only [t,highCost k,Nat.cast_nonneg (α:=ℝ) (S.factorization p)]
    have ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
    have t : (1:ℝ)≤S.factorization p := by exact_mod_cast k
    have u : (1:ℝ)≤w.factorization p := by
      exact_mod_cast (show 1≤w.factorization p from pr.factorization_pos_of_dvd nz dv)
    constructor <;> linarith only [t,u,costBound (w.factorization p)]
  constructor
  · apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (subLogs w S) (by norm_num)))
    rw [←naturalLogs w,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Hickerson.V]
    apply Finset.sum_le_sum
    intro p hp
    rw [←mul_assoc,←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (aux p hp).1 (nonnegative (Nat.mem_primeFactors.mp hp).1)
  intro R sub
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (subLogs w R) (by norm_num))
    (mul_le_mul_of_nonneg_left (subLogs w S) (by norm_num)))
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Hickerson.V]
  apply Finset.sum_le_sum
  intro p hp
  have ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp (sub hp)
  have t : (1:ℝ)≤R.factorization p := by
    exact_mod_cast (show 1≤R.factorization p from pr.factorization_pos_of_dvd nz dv)
  rw [←mul_assoc,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (nonnegative pr)
  linarith only [t,(aux p hp).2]

theorem primeWindow : Five.Window := by
  intro n hn
  obtain ⟨p,pr,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have odd := pr.odd_of_ne_two (by omega)
  exact ⟨p,⟨pr.pos,fun k => or_iff_not_imp_left.mpr (fun e => pr.coprime_iff_not_dvd.mpr e)⟩,
    pr.one_lt, Nat.odd_iff.mp odd, by omega,by omega⟩

private theorem logCap {R L : ℕ} (prR : 0<R) (bound : R≤2^L) :
    log (R:ℝ) ≤ (L:ℝ)*(694/1000) := by
  have l := Real.log_le_log (by positivity : (0:ℝ)<R) (by exact_mod_cast bound : (R:ℝ)≤2^L)
  rw [log_pow] at l
  exact le_trans l (mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg _))

theorem blockOfPair (estimate : Hickerson.PairEstimate) : Five.Estimate := by
  intro a w S oa eq ps deep
  have ha : 0<a := by omega
  have hc : 0<a+2 := by omega
  have pw : 0<w := eq.symm ▸ Nat.mul_pos ha hc
  have co : a.Coprime (a+2) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ⟨a/2,by omega⟩
  have adj : Nat.dist a (a+2)=2 := by unfold Nat.dist; omega
  have est := estimate a (a+2) ha hc co (by omega) (by omega)
  rw [← eq] at est
  have mem : ∀ p ∈ w.primeFactors, PrimeDivisor p ∧ 1<p ∧ p%2=1 ∧ p ∣ w := by
    intro p hp
    have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have ow : w%2=1 := by rw [eq,Nat.mul_mod,oa,show (a+2)%2=1 by omega]
    have : ¬2 ∣ p := fun h => (show ¬2 ∣ w by omega) (Nat.dvd_trans h dv)
    exact ⟨⟨pr.pos,fun n => or_iff_not_imp_left.mpr
      (fun h => pr.coprime_iff_not_dvd.mpr h)⟩,pr.one_lt,by omega,dv⟩
  have orders : ∀ p ∈ w.primeFactors, 5≤w.factorization p ∨ 1≤S.factorization p := by
    intro p hp
    obtain ⟨pr,l,op,d⟩ := mem p hp
    have pt := (Nat.mem_primeFactors.mp hp).1
    by_cases z : p^5 ∣ w
    · exact .inl ((pt.pow_dvd_iff_le_factorization pw.ne').mp z)
    exact .inr (pt.factorization_pos_of_dvd ps.ne' (deep p pr l op d z))
  obtain ⟨main,other⟩ := fees orders
  constructor
  · have s0 := Real.log_nonneg (by exact_mod_cast (show 1≤S from ps) : (1:ℝ)≤S)
    have lt : log (w:ℝ)<log ((2:ℝ)^578*S^46) := by
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow]; push_cast
      linarith only [est,main,Real.log_two_gt_d9,s0]
    have t := (Real.log_lt_log_iff (by positivity) (by positivity)).mp lt
    exact_mod_cast t
  intro R L K H prR bound subS cover check
  have sub : w.primeFactors ⊆ R.primeFactors := by
    intro p hp
    obtain ⟨pr,l,op,d⟩ := mem p hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,cover p pr l op d,prR.ne'⟩
  have fee := other R sub
  have ch : (6000000:ℝ)+694*(270*L+466*K) ≤ 69*693*((↑(2*H-1 : ℕ)):ℝ) := by exact_mod_cast check
  have low := mul_le_mul_of_nonneg_left (show (693:ℝ)/1000≤log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) (2*H-1))
  have lt : log (w:ℝ)<log ((2:ℝ)^(2*H-1)) := by
    rw [log_pow]
    linarith only [fee,est,logCap prR bound,logCap ps subS,ch,low]
  have t := (Real.log_lt_log_iff (by positivity) (by positivity)).mp lt
  exact_mod_cast t

theorem deepOfPair (estimate : Hickerson.PairEstimate) : DeepEstimate :=
  (blockOfPair estimate).pair

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.primeWindow
#print axioms DoubleFactorial.Odd.blockOfPair
#print axioms DoubleFactorial.Odd.deepOfPair
