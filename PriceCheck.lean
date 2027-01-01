import PriceCore

namespace DoubleFactorial.Odd.Price
def Fits (pair : Bool) (m t : Nat) : Prop :=
  t < (if pair then 313146 else 164402) ∧
  ∀ r ∈ (if pair then pairFloors else tripleFloors), r.1≤t → r.2≤m

theorem weaken {pair : Bool} {m n t u : Nat} (f : Fits pair m t) (le : m≤n) (lt : u≤t) :
    Fits pair n u :=
  ⟨Nat.lt_of_le_of_lt lt f.1,fun r hr h => Nat.le_trans (f.2 r hr (Nat.le_trans h lt)) le⟩

def admissible (pair : Bool) (a b : Nat) : Bool :=
  let t := bound pair (cost pair a b)
  Nat.ble b 99999 && Nat.ble (t+1) (if pair then 313146 else 164402) &&
    (if pair then pairFloors else tripleFloors).all (fun r => Nat.ble r.2 a || Nat.ble (t+1) r.1)

def check (pair : Bool) (a : Nat) : List Nat → Bool
  | [] => Nat.ble 100000 a
  | b::bs => admissible pair a b && check pair (b+1) bs

theorem sound {pair : Bool} {a m : Nat} {bs : List Nat} (ok : check pair a bs = true)
    (lo : a≤m) (sm : m<100000) : Fits pair m (bound pair (cost pair m m)) := by
  induction bs generalizing a with
  | nil =>
    rw [check,Nat.ble_eq] at ok
    omega
  | cons b bs ih =>
    rw [check,Bool.and_eq_true] at ok
    by_cases le : m≤b
    · have h := ok.1
      simp only [admissible,Bool.and_eq_true,Nat.ble_eq] at h
      apply weaken _ lo (costBound pair lo le (by omega))
      refine ⟨h.1.2,?_⟩
      intro r hr under
      have t := List.all_eq_true.mp h.2 r hr
      rw [Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at t
      omega
    exact ih ok.2 (by omega)

end DoubleFactorial.Odd.Price
