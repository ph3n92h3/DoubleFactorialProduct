import OddProduct

/-! Divisibility and coprimality along a decreasing list of odd indices. -/
namespace DoubleFactorial.Odd

theorem nested {u v : Nat} (pu : u%2 = 1) (pv : v%2 = 1) (uv : u ≤ v) :
    df u ∣ df v := by
  have e : v = u + 2*((v-u)/2) := by omega
  rw [e, split]
  exact Nat.dvd_mul_left _ _

theorem element {u v : Nat} (pu : u%2 = 1) (pv : v%2 = 1) (uv : u ≤ v) :
    u ∣ df v := by
  apply Nat.dvd_trans _ (nested pu pv uv)
  match u with
  | 0 => omega
  | 1 => exact Nat.one_dvd _
  | x+2 => rw [df]; exact Nat.dvd_mul_right _ _

private theorem coprimeChain {q z b : Nat} {xs : List Nat} (ch : chain b xs)
    (hz : b ≤ z) (pz : z%2 = 1) (cp : q.Coprime (df z)) : q.Coprime (value xs) := by
  induction xs generalizing b with
  | nil => exact Nat.coprime_one_right _
  | cons x xs ih =>
    obtain ⟨_,px,xb,t⟩ := ch
    have xz := Nat.le_trans xb hz
    exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (nested px pz xz) cp)
      (ih t xz)

theorem forced {q z b : Nat} {xs : List Nat} (ch : chain b xs) (pz : z%2 = 1)
    (cp : q.Coprime (df z)) (big : 1 < q) (div : q ∣ value xs) :
    z < b ∧ df (z+2) ∣ value xs := by
  cases xs with
  | nil => have := Nat.dvd_one.mp div; omega
  | cons x xs =>
    obtain ⟨hx,px,xb,t⟩ := ch
    have lt : z < x := by
      apply Nat.lt_of_not_ge
      intro xz
      have h : chain x (x::xs) := ⟨hx,px,Nat.le_refl _,t⟩
      have := (coprimeChain h xz pz cp).eq_one_of_dvd div
      omega
    exact ⟨by omega, Nat.dvd_mul_right_of_dvd (nested (by omega) px (by omega)) _⟩

end DoubleFactorial.Odd
