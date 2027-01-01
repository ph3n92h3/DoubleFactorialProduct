import upstream.JuDistance
import PriceCore

namespace DoubleFactorial.Odd.Ju
open Real Price
noncomputable section

private theorem bitUpper {p e : ℕ} (pos : 0<p) (h : p^256 ≤ 2^e) : bits p*256 ≤ e := by
  have t := Real.log_le_log (show (0:ℝ)<(p:ℝ)^256 by positivity)
    (show (p:ℝ)^256 ≤ 2^e by exact_mod_cast h)
  rw [log_pow,log_pow] at t
  push_cast at t
  rw [bits,div_mul_eq_mul_div,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),mul_comm]
  exact t

private def small (n : ℕ) := (if 3≤n then 406 else 0) + (if 5≤n then 595 else 0)

private def pot (m : ℕ) (pair : Bool) (p : ℕ) : ℝ :=
  89192*((small p : ℝ)+(theta p : ℝ)) - (rebate m p (bands pair) : ℝ)

private theorem delta {m p : ℕ} {pair : Bool} (h : 1≤p) (sm : p<100000) :
    pot m pair p - pot m pair (p-1) =
      89192*((small p : ℝ)-small (p-1)) + (89192-(discount (m/p) (bands pair) : ℝ))*inc p := by
  unfold pot
  rw [rebateStep h sm _ (posBands _),inc]
  push_cast
  rw [Nat.cast_sub (increasing (by omega : p-1≤p) sm)]
  ring

private theorem potMono {m p : ℕ} {pair : Bool} (sm : p<100000) :
    0 ≤ pot m pair p - pot m pair (p-1) := by
  by_cases h : 1≤p
  · rw [delta h sm]
    have a : (small (p-1) : ℝ) ≤ small p := by
      exact_mod_cast (show small (p-1) ≤ small p by unfold small; split_ifs <;> omega)
    have b : (discount (m/p) (bands pair) : ℝ) ≤ 89192 := by exact_mod_cast discBound _ _
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr a))
      (mul_nonneg (sub_nonneg.mpr b) (Nat.cast_nonneg _))
  rw [show p-1=p by omega,sub_self]

private theorem singlePrice {p k m : ℕ} {pair : Bool} (pr : p.Prime) (op : p%2=1)
    (sm : p<100000) (val : pair=true → (m/p+1)/2≤k) :
    (penalty p k : ℝ)*bits p*256 ≤ pot m pair p - pot m pair (p-1) := by
  have pp := pr.one_lt
  have nn : 0 ≤ bits p*256 :=
    mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast pr.one_le))
      (Real.log_nonneg (by norm_num))) (by norm_num)
  have b : (discount (m/p) (bands pair) : ℝ) ≤ 89192 := by exact_mod_cast discBound _ _
  rw [delta pr.pos sm,mul_assoc]
  by_cases big : 7≤p
  · have jac : penalty p k + (discount (m/p) (bands pair) : ℤ) ≤ 89192 := by
      cases pair
      · simpa only [bands,Bool.false_eq_true,ite_false,discount,Int.natCast_zero,add_zero] using pen_le p k
      exact joint big (val rfl)
    have fee : (penalty p k : ℝ) ≤ 89192 - (discount (m/p) (bands pair) : ℝ) := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast jac
    have eq : small p = small (p-1) := by
      unfold small
      split_ifs <;> omega
    rw [eq,sub_self,mul_zero,zero_add]
    apply mul_le_mul fee _ nn (sub_nonneg.mpr b)
    apply bitUpper pr.pos (increment sm op big _)
    intro a ha lt dv
    rcases (Nat.dvd_prime pr).mp dv with e|e <;> omega
  have fee : (penalty p k : ℝ) ≤ 89192 := by exact_mod_cast pen_le _ _
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr b) (Nat.cast_nonneg _)))
  apply mul_le_mul fee _ nn (by norm_num)
  rcases (show p=3 ∨ p=5 by omega) with rfl|rfl
  · have t := bitUpper (p:=3) (e:=406) (by decide) (by decide +kernel)
    norm_num [small] at t ⊢
    exact t
  have t := bitUpper (p:=5) (e:=595) (by decide) (by decide +kernel)
  norm_num [small] at t ⊢
  linarith only [t]

private theorem rebate_zero (m : ℕ) (ds : List (ℕ × ℕ)) : rebate m 0 ds = 0 := by
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    obtain ⟨d,w⟩ := x
    rw [rebate, Nat.min_eq_left (Nat.zero_le _),show theta 0=0 by decide +kernel,ih,mul_zero,add_zero]

private theorem telescope (m : ℕ) (pair : Bool) (n : ℕ) :
    ∑ p ∈ Finset.range (n+1), (pot m pair p - pot m pair (p-1)) = pot m pair n := by
  induction n with
  | zero => simp [pot,small,rebate_zero,show theta 0=0 by decide +kernel]
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.add_sub_cancel]; ring

theorem summedPrice {w m : ℕ} {pair : Bool} (lo : 7≤m) (sm : m<100000)
    (supp : ∀ p ∈ w.primeFactors, p%2=1 ∧ p≤m ∧
      (pair=true → (m/p+1)/2≤w.factorization p)) :
    priceSum w * 256 ≤ (cost pair m m : ℝ) := by
  have sub : w.primeFactors ⊆ Finset.range (m+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (supp p hp).2.1)
  unfold priceSum
  rw [Finset.sum_mul]
  apply le_trans (b := ∑ p ∈ w.primeFactors, (pot m pair p - pot m pair (p-1)))
  · apply Finset.sum_le_sum
    intro p hp
    obtain ⟨o,l,h⟩ := supp p hp
    exact singlePrice (Nat.mem_primeFactors.mp hp).1 o (by omega) h
  apply le_trans (b := ∑ p ∈ Finset.range (m+1), (pot m pair p - pot m pair (p-1)))
  · apply Finset.sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    have := Finset.mem_range.mp hp
    exact potMono (by omega)
  rw [telescope,pot,show small m=1001 by unfold small; split_ifs <;> omega]
  have t : 89192*(1001+theta m) ≤ cost pair m m + rebate m m (bands pair) := by
    unfold cost; omega
  apply sub_le_iff_le_add.mpr
  exact_mod_cast t

end
end DoubleFactorial.Odd.Ju
#print axioms DoubleFactorial.Odd.Ju.summedPrice
