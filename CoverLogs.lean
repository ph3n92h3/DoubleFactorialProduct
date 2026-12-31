import LogRows.S0
import LogRows.S1
import LogRows.S2
import LogRows.S3
import LogRows.S4
import CoverArithmetic

namespace DoubleFactorial.Odd.Cover

private def Good (a n : Nat) := ∀ j, a ≤ j → j < a+n → stepOK j = true

private theorem spanProof {a n : Nat} (ok : span a n = true) : Good a n := by
  intro j lo hi
  induction n with
  | zero => omega
  | succ n ih =>
    rw [span, Bool.and_eq_true] at ok
    by_cases eqn : j = a+n
    · rw [eqn]; exact ok.1
    · exact ih ok.2 (by omega)

private theorem merge {a n b k : Nat} (l : Good a n) (r : Good b k) (e : a+n=b) :
    Good a (n+k) := by
  intro j lo hi
  by_cases h : j < b
  · exact l j lo (by omega)
  · exact r j (by omega) (by omega)

private theorem verified : Good 0 49999 :=
  (merge (merge (merge (merge (merge (merge (spanProof ok0)
    (merge (spanProof ok500)
    (spanProof ok1000) rfl) rfl)
    (merge (spanProof ok1500)
    (merge (spanProof ok2000)
    (spanProof ok2500) rfl) rfl) rfl)
    (merge (merge (spanProof ok3000)
    (merge (spanProof ok3500)
    (spanProof ok4000) rfl) rfl)
    (merge (spanProof ok4500)
    (merge (spanProof ok5000)
    (spanProof ok5500) rfl) rfl) rfl) rfl)
    (merge (merge (merge (spanProof ok6000)
    (merge (spanProof ok6500)
    (spanProof ok7000) rfl) rfl)
    (merge (spanProof ok7500)
    (merge (spanProof ok8000)
    (spanProof ok8500) rfl) rfl) rfl)
    (merge (merge (spanProof ok9000)
    (merge (spanProof ok9500)
    (spanProof ok10000) rfl) rfl)
    (merge (merge (spanProof ok10500)
    (spanProof ok11000) rfl)
    (merge (spanProof ok11500)
    (spanProof ok12000) rfl) rfl) rfl) rfl) rfl)
    (merge (merge (merge (merge (spanProof ok12500)
    (merge (spanProof ok13000)
    (spanProof ok13500) rfl) rfl)
    (merge (spanProof ok14000)
    (merge (spanProof ok14500)
    (spanProof ok15000) rfl) rfl) rfl)
    (merge (merge (spanProof ok15500)
    (merge (spanProof ok16000)
    (spanProof ok16500) rfl) rfl)
    (merge (spanProof ok17000)
    (merge (spanProof ok17500)
    (spanProof ok18000) rfl) rfl) rfl) rfl)
    (merge (merge (merge (spanProof ok18500)
    (merge (spanProof ok19000)
    (spanProof ok19500) rfl) rfl)
    (merge (spanProof ok20000)
    (merge (spanProof ok20500)
    (spanProof ok21000) rfl) rfl) rfl)
    (merge (merge (spanProof ok21500)
    (merge (spanProof ok22000)
    (spanProof ok22500) rfl) rfl)
    (merge (merge (spanProof ok23000)
    (spanProof ok23500) rfl)
    (merge (spanProof ok24000)
    (spanProof ok24500) rfl) rfl) rfl) rfl) rfl) rfl)
    (merge (merge (merge (merge (merge (spanProof ok25000)
    (merge (spanProof ok25500)
    (spanProof ok26000) rfl) rfl)
    (merge (spanProof ok26500)
    (merge (spanProof ok27000)
    (spanProof ok27500) rfl) rfl) rfl)
    (merge (merge (spanProof ok28000)
    (merge (spanProof ok28500)
    (spanProof ok29000) rfl) rfl)
    (merge (spanProof ok29500)
    (merge (spanProof ok30000)
    (spanProof ok30500) rfl) rfl) rfl) rfl)
    (merge (merge (merge (spanProof ok31000)
    (merge (spanProof ok31500)
    (spanProof ok32000) rfl) rfl)
    (merge (spanProof ok32500)
    (merge (spanProof ok33000)
    (spanProof ok33500) rfl) rfl) rfl)
    (merge (merge (spanProof ok34000)
    (merge (spanProof ok34500)
    (spanProof ok35000) rfl) rfl)
    (merge (merge (spanProof ok35500)
    (spanProof ok36000) rfl)
    (merge (spanProof ok36500)
    (spanProof ok37000) rfl) rfl) rfl) rfl) rfl)
    (merge (merge (merge (merge (spanProof ok37500)
    (merge (spanProof ok38000)
    (spanProof ok38500) rfl) rfl)
    (merge (spanProof ok39000)
    (merge (spanProof ok39500)
    (spanProof ok40000) rfl) rfl) rfl)
    (merge (merge (spanProof ok40500)
    (merge (spanProof ok41000)
    (spanProof ok41500) rfl) rfl)
    (merge (spanProof ok42000)
    (merge (spanProof ok42500)
    (spanProof ok43000) rfl) rfl) rfl) rfl)
    (merge (merge (merge (spanProof ok43500)
    (merge (spanProof ok44000)
    (spanProof ok44500) rfl) rfl)
    (merge (spanProof ok45000)
    (merge (spanProof ok45500)
    (spanProof ok46000) rfl) rfl) rfl)
    (merge (merge (spanProof ok46500)
    (merge (spanProof ok47000)
    (spanProof ok47500) rfl) rfl)
    (merge (merge (spanProof ok48000)
    (spanProof ok48500) rfl)
    (merge (spanProof ok49000)
    (spanProof ok49500) rfl) rfl) rfl) rfl) rfl) rfl) rfl)

theorem digits (i : Nat) (hi : i ≤ 49999) :
    i ≤ S i ∧ 2^(S i - i) ≤ (df (2*i+1))^256 ∧ (df (2*i+1))^256 ≤ 2^S i := by
  induction i with
  | zero => exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  | succ i ih =>
    obtain ⟨le,low,high⟩ := ih (by omega)
    have test := verified i (by omega) (by omega)
    simp only [stepOK, Bool.and_eq_true, Nat.ble_eq] at test
    obtain ⟨⟨h1,h2⟩,h3⟩ := test
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega, df, Nat.mul_pow]
    refine ⟨by omega,?_,?_⟩
    · rw [show S (i+1)-(i+1) = (S (i+1)-S i-1)+(S i-i) by omega, Nat.pow_add]
      exact Nat.mul_le_mul h2 low
    · have h := Nat.mul_le_mul h3 high
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at h
      exact h

theorem monoS {i j : Nat} (le : i ≤ j) (h : j ≤ 49999) : S i ≤ S j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j t ih =>
    have test := verified j (by omega) (by omega)
    simp only [stepOK, Bool.and_eq_true, Nat.ble_eq] at test
    have := ih (by omega)
    change S i ≤ S (j+1)
    omega

theorem sizeBound {b : Nat} {xs : List Nat} (ch : chain b xs) (h : b/2 ≤ 49999) :
    (value xs)^256 ≤ 2^(sumBy S xs) := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨_,par,xb,tail⟩ := ch
    have bound := (digits (x/2) (by omega)).2.2
    rw [show 2*(x/2)+1=x by omega] at bound
    change (df x * value xs)^256 ≤ 2^(S (x/2) + sumBy S xs)
    rw [Nat.mul_pow,Nat.pow_add]
    exact Nat.mul_le_mul bound (ih tail (by omega))

end DoubleFactorial.Odd.Cover

