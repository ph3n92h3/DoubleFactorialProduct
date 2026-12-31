import CoverLogs
namespace DoubleFactorial.Odd.Cover

structure Plane where
  a : Nat
  b : Nat
  g : Nat

def Plane.cost (v : Plane) (x y z : Nat) := v.a*x + v.b*y + v.g*z

theorem Plane.mono {x y z x' y' z' : Nat} (v : Plane)
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    v.cost x y z ≤ v.cost x' y' z' :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    (Nat.mul_le_mul_left _ hz)

def Plane.upper (v : Plane) (p i : Nat) :=
  v.a*V 3 i + (bif Nat.beq v.b 0 then 0 else v.b*V 5 i) +
    (bif Nat.beq v.g 0 then 0 else v.g*V p i)

private theorem upper_eq (v : Plane) (p i : Nat) :
    v.upper p i = v.cost (V 3 i) (V 5 i) (V p i) := by
  have elim (a b : Nat) : (bif Nat.beq a 0 then 0 else a*b) = a*b := by
    cases a <;> simp [Nat.beq]
  unfold Plane.upper Plane.cost
  rw [elim,elim]

/-- Use monotonicity on each subinterval, bisecting only where necessary. -/
def Plane.check (v : Plane) (p : Nat) : Nat → Nat → Nat → Bool
  | 0, l, h => Nat.ble (S h) (v.upper p l)
  | k+1, l, h =>
    Nat.ble (S h) (v.upper p l) ||
      (v.check p k l ((l+h)/2) && v.check p k ((l+h)/2+1) h)

theorem Plane.single {v : Plane} {p k l h i : Nat} (hp : 0 < p)
    (ok : v.check p k l h = true) (lo : l ≤ i) (hi : i ≤ h) (bound : h ≤ 49999) :
    S i ≤ v.cost (V 3 i) (V 5 i) (V p i) := by
  have aux : ∀ j m, j ≤ i → i ≤ m → m ≤ 49999 → Nat.ble (S m) (v.upper p j) = true →
      S i ≤ v.cost (V 3 i) (V 5 i) (V p i) := by
    intro j m a b c test
    rw [Nat.ble_eq,upper_eq] at test
    exact Nat.le_trans (monoS b c) (Nat.le_trans test
      (v.mono (monoV (by decide) a) (monoV (by decide) a) (monoV hp a)))
  induction k generalizing l h with
  | zero => exact aux l h lo hi bound ok
  | succ k ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with yes | ⟨left,right⟩
    · exact aux l h lo hi bound yes
    by_cases le : i ≤ (l+h)/2
    · exact ih left lo le (by omega)
    exact ih right (by omega) hi bound

theorem Plane.sum {v : Plane} {p n b : Nat} {xs : List Nat} (hp : 0 < p)
    (ok : v.check p 16 1 n = true) (bound : n ≤ 49999)
    (ch : chain b xs) (max : b/2 ≤ n) :
    sumBy S xs ≤ v.cost (T 3 xs) (T 5 xs) (T p xs) := by
  induction xs generalizing b with
  | nil => simp [sumBy,T,cost]
  | cons x xs ih =>
    obtain ⟨low,_,le,tail⟩ := ch
    have t := Nat.add_le_add (single (i:=x/2) hp ok (by omega) (by omega) bound)
      (ih tail (by omega))
    simp only [sumBy,T,cost,Nat.mul_add] at t ⊢
    omega

end DoubleFactorial.Odd.Cover
