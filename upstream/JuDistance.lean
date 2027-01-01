import DistanceBound
import upstream.JuHeight

namespace DoubleFactorial.Odd.Ju
open Real
noncomputable section
set_option exponentiation.threshold 8192

/-- The outstanding spectral obligation at the two placements, restricted
    to exactly the integer triples used by the double-factorial proof. -/
def SpectralRows (a b : Row) : Prop :=
  ∀ A B C : ℕ, (A=2 ∨ A=4) → B%2=1 → C=B+A → 2^64≤C →
    RowInequality a A B C ∧ RowInequality b A B C

theorem pen_le (p k : ℕ) : penalty p k ≤ 89192 := by
  by_cases e : p=3 ∨ p=5
  · rw [penalty,ite_eq_left e]
  have h : (List.range 121).all (fun i => decide (penalty 7 i ≤ 89192)) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp h (min k 120) (List.mem_range.mpr (by omega)))
  by_cases sm : k≤120
  · rw [Nat.min_eq_left sm] at t
    simpa only [penalty,e,show ¬((7:ℕ)=3 ∨ (7:ℕ)=5) by decide, ite_false] using t
  rw [penalty,ite_eq_right e,ite_eq_left (by omega : 120≤k)]
  decide

private theorem supportPrice {w R : ℕ} (hr : 0<R)
    (sub : w.primeFactors ⊆ R.primeFactors) :
    priceSum w ≤ 89192*bits R := by
  have nn {p : ℕ} (hp : p.Prime) : 0 ≤ log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have logs : ∑ p ∈ R.primeFactors, (R.factorization p : ℝ)*log p = log R :=
    (Real.log_nat_eq_sum_factorization R).symm
  unfold priceSum bits
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
  rw [← logs, Finset.mul_sum]
  apply le_trans (b := ∑ p ∈ w.primeFactors, (89192 : ℝ)*((R.factorization p : ℝ)*log p))
  · apply Finset.sum_le_sum
    intro p hp
    have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (sub hp)
    have ge : (1 : ℝ) ≤ R.factorization p := by
      exact_mod_cast (show 1≤R.factorization p from pr.factorization_pos_of_dvd hr.ne' dv)
    have pen : (penalty p (w.factorization p) : ℝ) ≤ 89192 := by exact_mod_cast pen_le _ _
    exact le_trans (mul_le_mul_of_nonneg_right pen (nn pr))
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (nn pr) ge) (by norm_num))
  apply Finset.sum_le_sum_of_subset_of_nonneg sub
  intro p hp _
  exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (nn (Nat.mem_primeFactors.mp hp).1))

private theorem convertHeight {C R : ℕ} (pc : 0<C) (pr : 0<R)
    (h : 39022*bits C ≤ 2*cap C + 41860 + 89192*bits R) :
    C^100 ≤ 2^6400*R^229 := by
  have h2 : 0<log 2 := Real.log_pos (by norm_num)
  have fee : cap C ≤ 917711 := by unfold cap; split <;> norm_num
  have rr : 0≤log (R:ℝ) := log_nonneg (by exact_mod_cast (show 1≤R from pr))
  have rc : 0≤bits R := div_nonneg rr h2.le
  have z : 100*bits C ≤ 6400 + 229*bits R := by linarith only [fee,rc,h]
  unfold bits at z
  rw [← mul_div_assoc,← mul_div_assoc,add_div' _ _ _ h2.ne'] at z
  have w := (div_le_div_iff_of_pos_right h2).mp z
  have lt : log (↑(C^100) : ℝ) ≤ log (↑(2^6400*R^229 : ℕ) : ℝ) := by
    rw [Nat.cast_mul (2^6400),Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast
    linarith only [w]
  have g := (Real.log_le_log_iff (by positivity) (by positivity)).mp lt
  exact_mod_cast g

theorem distanceOfRows {a b : Row} (ok : valid a b=true) (rows : SpectralRows a b) :
    DistanceHeight := by
  intro A B C R small ob eq pr cover
  by_cases high : 2^64≤C
  · have sub : (B*C).primeFactors ⊆ R.primeFactors := by
      intro p hp
      obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
      have ow : B*C%2=1 := by rw [Nat.mul_mod,ob,show C%2=1 by omega]
      have op : p%2=1 := by
        have : ¬2 ∣ p := fun h => (show ¬2 ∣ B*C by omega) (Nat.dvd_trans h dv)
        omega
      have pp : PrimeDivisor p :=
        ⟨prime.pos,fun n => or_iff_not_imp_left.mpr (fun h => prime.coprime_iff_not_dvd.mpr h)⟩
      exact Nat.mem_primeFactors.mpr ⟨prime,cover _ pp prime.one_lt op dv,pr.ne'⟩
    obtain ⟨x,y⟩ := rows A B C small ob eq high
    exact convertHeight (by omega) pr (le_trans (heightOfRows ok small x y)
      (add_le_add_right (supportPrice pr sub) _))
  have z := Nat.pow_le_pow_left (show C≤2^64 by omega) 100
  rw [← Nat.pow_mul,show 64*100=6400 by decide] at z
  exact Nat.le_trans z (Nat.le_mul_of_pos_right _ (Nat.pow_pos pr))

end
end DoubleFactorial.Odd.Ju
#print axioms DoubleFactorial.Odd.Ju.distanceOfRows
