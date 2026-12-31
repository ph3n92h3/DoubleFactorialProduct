import OddThirteen

/-! Integer size estimates for products with unrestricted indices and multiplicities. -/
namespace DoubleFactorial.Odd
open Rank

namespace Mass

theorem index {u : Nat} (o : u%2=1) : u ≤ 6*ord 3 u+1 := by
  rw [recEq (by decide : 1<3)]
  unfold half
  omega

theorem single {u : Nat} (o : u%2=1) : df u ≤ u^((u-1)/2) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    match u with
    | 0 => omega
    | 1 => exact Nat.le_refl _
    | u+2 =>
      rw [df,show (u+2-1)/2=(u-1)/2+1 by omega,Nat.pow_succ,Nat.mul_comm _ (u+2)]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (ih u (by omega) (by omega))
        (Nat.pow_le_pow_left (by omega) _))

private theorem sumBound {b t : Nat} {xs : List Nat} (ch : chain b xs)
    (bound : total 3 xs ≤ t) : value xs ≤ (6*t+1)^(3*total 3 xs) := by
  induction xs generalizing b with
  | nil => simp [value,total]
  | cons u us ih =>
    obtain ⟨_,o,_,tail⟩ := ch
    rw [total] at bound ⊢
    rw [Nat.mul_add,Nat.pow_add]
    have g := index o
    exact Nat.mul_le_mul
      (Nat.le_trans (single o) (Nat.le_trans
        (Nat.pow_le_pow_left (show u≤6*t+1 by omega) _)
        (Nat.pow_le_pow_right (by omega) (by omega))))
      (ih tail (by omega))

theorem ceiling {b : Nat} {xs : List Nat} (ch : chain b xs) :
    value xs ≤ (6*total 3 xs+1)^(3*total 3 xs) :=
  sumBound ch (Nat.le_refl _)

private theorem binary (t : Nat) : 6*t+1 ≤ 2^(3*t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.mul_succ 3,Nat.pow_add]
    omega

theorem height {b : Nat} {xs : List Nat} (ch : chain b xs) :
    value xs ≤ 2^(9*(total 3 xs)^2) := by
  have h := Nat.le_trans (ceiling ch) (Nat.pow_le_pow_left (binary _) _)
  rw [← Nat.pow_mul,Nat.mul_mul_mul_comm] at h
  rw [Nat.pow_two]
  exact h

/-- The exponent at an arbitrary prime contributes to the same scalar T. -/
theorem contribution {b p k : Nat} {xs : List Nat} (ch : chain b xs) (hp : PrimeDivisor p)
    (o : p%2=1) (big : 1<p) (d : p^k ∣ value xs) :
    k*(p-1) ≤ 6*total 3 xs := by
  have g := ((valueExact hp o big ch).iff big).mp d
  have h := Nat.le_trans (Nat.mul_le_mul_right _ g)
    (totalCompare (by decide : 3≤3) big xs)
  have l := Nat.mul_le_mul_left k (show p-1≤6*ord 3 p by have := index o; omega)
  rw [Nat.mul_left_comm] at l
  omega

private theorem layerFact (n : Nat) :
    ∃ r, fact n = 3^(n/3)*fact (n/3)*r ∧ Nat.Coprime 3 r := by
  induction n with
  | zero => exact ⟨1,rfl,Nat.coprime_one_right _⟩
  | succ n ih =>
    obtain ⟨r,e,co⟩ := ih
    rw [fact,e]
    by_cases dv : 3 ∣ n+1
    · have h : n+1=3*(n/3+1) := by omega
      rw [show (n+1)/3=n/3+1 by omega, fact, Nat.pow_succ,h]
      exact ⟨r,by ac_rfl,co⟩
    · rw [show (n+1)/3=n/3 by omega]
      exact ⟨(n+1)*r,by ac_rfl,((Orders.three.2 _).resolve_left dv).mul_right co⟩

theorem factBound (n : Nat) : ∃ f, 2*f≤n ∧ Exact 3 f (fact n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n; exact ⟨0,by decide,1,rfl,Nat.coprime_one_right _⟩
    obtain ⟨r,e,c⟩ := layerFact n
    obtain ⟨f,h,s,g,d⟩ := ih (n/3) (by omega)
    exact ⟨n/3+f,by omega,s*r,by rw [e,g,Nat.pow_add]; ac_rfl,d.mul_right c⟩

theorem poly (t : Nat) (lo : 24≤t) : t^8 ≤ 3^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases lt : t<24
    · rw [show t=23 by omega]; decide +kernel
    specialize ih (by omega)
    have h := Nat.pow_le_pow_left (show 24*(t+1)≤25*t by omega) 8
    rw [Nat.mul_pow,Nat.mul_pow] at h
    have g := Nat.mul_le_mul_right (t^8) (by decide : 25^8≤24^8*3)
    have a := Nat.mul_le_mul_left (24^8*3) ih
    rw [Nat.pow_succ 3 t]
    omega

theorem absorb {t f h u : Nat} (hu : u≤3^h) (hh : 1≤h)
    (ineq : 3^(t-f) ≤ 1296*u^6*t^4) : t ≤ 12*h+2*f+14 := by
  by_cases lo : 24≤t
  · have c := Nat.mul_le_mul (by decide : 1296≤3^7) (Nat.pow_le_pow_left hu 6)
    rw [← Nat.pow_mul,← Nat.pow_add] at c
    have a := Nat.pow_le_pow_left (Nat.le_trans ineq (Nat.mul_le_mul_right _ c)) 2
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at a
    have b := Nat.le_trans a (Nat.mul_le_mul_left _ (poly t lo))
    rw [← Nat.pow_add] at b
    have := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp b
    omega
  omega

end Mass
end DoubleFactorial.Odd
