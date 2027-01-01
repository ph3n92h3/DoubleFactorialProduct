import PrimeRatio
import OddRadical

namespace DoubleFactorial.Odd.Primorial

private theorem posFact (n : Nat) : 0<fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega : 0<n+1) ih

private theorem cover30 (k : Nat) :
    ∃ P, 0<P ∧ P≤2^((193*k+1400)/4) ∧
      ∀ p, PrimeDivisor p → 1<p → p≤30*k → p ∣ P := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨R,pr,eq,hit⟩ := quotient (30*k)
    have ub : R≤2^(40*k) := by
      have h := ratio k
      rw [eq] at h
      exact Nat.le_of_mul_le_mul_left h
        (Nat.mul_pos (Nat.mul_pos (posFact _) (posFact _)) (posFact _))
    have aux : ∃ P, 0<P ∧ P≤2^((193*k+1400)/4-40*k) ∧
        ∀ p, PrimeDivisor p → 1<p → p≤5*k → p ∣ P := by
      by_cases low : k≤193
      · obtain ⟨P,p,l,h⟩ := Uniform.primeCover (5*k)
        rw [show 4=2^2 by decide,← Nat.pow_mul] at l
        exact ⟨P,p,Nat.le_trans l (Nat.pow_le_pow_right (by decide) (by omega)),h⟩
      obtain ⟨P,p,l,h⟩ := ih ((k+5)/6) (by omega)
      exact ⟨P,p,Nat.le_trans l (Nat.pow_le_pow_right (by decide) (by omega)),
        fun q pr big le => h q pr big (by omega)⟩
    obtain ⟨P,p,l,h⟩ := aux
    refine ⟨P*R,Nat.mul_pos p pr,?_,?_⟩
    · apply Nat.le_trans (Nat.mul_le_mul l ub)
      rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
      exact Nat.le_refl _
    intro q qr l le
    by_cases small : q≤5*k
    · exact Nat.dvd_mul_right_of_dvd (h q qr l small) _
    exact Nat.dvd_mul_left_of_dvd (hit q l qr (by omega) le) _

/-- A table-free Chebyshev bound. No asymptotic prime estimates are needed. -/
theorem sharpCover (m : Nat) :
    ∃ P, 0<P ∧ P≤2^((193*m+47600)/120) ∧
      ∀ p, PrimeDivisor p → 1<p → p≤m → p ∣ P := by
  obtain ⟨P,p,l,h⟩ := cover30 ((m+29)/30)
  exact ⟨P,p,Nat.le_trans l (Nat.pow_le_pow_right (by decide) (by omega)),
    fun q pr big le => h q pr big (by omega)⟩

theorem largeCover (m : Nat) (big : 100000≤m) :
    ∃ P, 0<P ∧ P≤2^(1613*m/1000) ∧
      ∀ p, PrimeDivisor p → 1<p → p≤m → p ∣ P := by
  obtain ⟨P,p,l,h⟩ := sharpCover m
  exact ⟨P,p,Nat.le_trans l (Nat.pow_le_pow_right (by decide) (by omega)),h⟩

end DoubleFactorial.Odd.Primorial
#print axioms DoubleFactorial.Odd.Primorial.sharpCover
#print axioms DoubleFactorial.Odd.Primorial.largeCover
