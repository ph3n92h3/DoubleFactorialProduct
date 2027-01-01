import upstream.JuPrice
import PricePlacement

namespace DoubleFactorial.Odd.Ju
open Real Price
noncomputable section

private theorem lowerBits {C : ℕ} (h : 0<C) : (C.log2 : ℝ)≤bits C := by
  have u := Nat.log2_self_le (n:=C) h.ne'
  have t := Real.log_le_log (show (0:ℝ)<2^C.log2 by positivity)
    (show (2:ℝ)^C.log2 ≤ C by exact_mod_cast u)
  rw [Real.log_pow] at t
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr t

private theorem round {n w f : ℕ} {s h : ℝ} (low : (n:ℝ)≤h)
    (high : 39022*h ≤ 2*(f:ℝ) + 41860 + s) (bound : s*256≤(w:ℝ)) :
    n ≤ capAt w f := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<39022*256)).mpr
  have z : (n:ℝ)*(39022*256)≤(2*(f:ℝ)+41860)*256+w := by linarith only [low,high,bound]
  exact_mod_cast z

private theorem sharp {C w : ℕ} {s : ℝ} (h : 2^64≤C)
    (high : 39022*bits C ≤ 2*cap C + 41860 + s) (bound : s*256≤(w:ℝ)) :
    C.log2 ≤ upper w := by
  have low := lowerBits (show 0<C by omega)
  unfold upper
  by_cases top : 2^162≤C
  · rw [cap,ite_eq_left top] at high
    have r := round (f:=840075) low (by simpa using high) bound
    omega
  rw [cap,ite_eq_right top] at high
  have r := round (f:=917711) low (by simpa using high) bound
  have k : C.log2<162 := Nat.lt_of_not_ge (fun e => top ((Nat.le_log2 (by omega)).mp e))
  omega

theorem priceOfRows {a b : Row} (ok : valid a b=true) (rows : SpectralRows a b) :
    PricedHeight := by
  intro pair m B C lo sm ob eq cover
  by_cases large : 2^64≤C
  · let A := if pair then 2 else 4
    have little : A=2 ∨ A=4 := by unfold A; split <;> simp
    obtain ⟨l,r⟩ := rows A B C little ob eq large
    apply sharp large (heightOfRows ok little l r)
    apply summedPrice lo sm
    intro p hp
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
    have op : p%2=1 := by
      have oc : C%2=1 := by change C=B+A at eq; omega
      have ow : B*C%2=1 := by rw [Nat.mul_mod,ob,oc]
      have : ¬2 ∣ p := fun h => (show ¬2 ∣ B*C by omega) (Nat.dvd_trans h dv)
      omega
    have pp : PrimeDivisor p :=
      ⟨pr.pos,fun n => or_iff_not_imp_left.mpr (fun h => pr.coprime_iff_not_dvd.mpr h)⟩
    obtain ⟨le,h⟩ := cover p pp pr.one_lt op dv
    exact ⟨op,le,fun e => (pr.pow_dvd_iff_le_factorization nz).mp (h e)⟩
  have pos : 0<C := by split at eq <;> omega
  have k : C.log2<64 := Nat.lt_of_not_ge (fun e => large ((Nat.le_log2 pos.ne').mp e))
  unfold upper
  omega

theorem analyticOfRows {a b : Row} (ok : valid a b=true) (rows : SpectralRows a b) :
    AnalyticEstimate := estimateOfPrices (distanceOfRows ok rows) (priceOfRows ok rows)

theorem classifyOfRows {a b : Row} (ok : valid a b=true) (rows : SpectralRows a b) :
    Classification := classificationOfEstimate (analyticOfRows ok rows)

end
end DoubleFactorial.Odd.Ju
#print axioms DoubleFactorial.Odd.Ju.priceOfRows
#print axioms DoubleFactorial.Odd.Ju.analyticOfRows
#print axioms DoubleFactorial.Odd.Ju.classifyOfRows
