import OddOrders
import OddProduct

/-! Legendre sums for the odd part of an interval. No bound on the prime or index. -/
namespace DoubleFactorial.Odd.Rank

def half (n : Nat) := (n+1)/2

def ord (p n : Nat) : Nat :=
  if _h : 1 < p ∧ p ≤ n then half (n/p) + ord p (n/p) else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) _h.1

theorem zero {p n : Nat} (h : n < p) : ord p n = 0 := by
  rw [ord, dite_eq_right (by omega)]

theorem recEq {p : Nat} (hp : 1 < p) (n : Nat) :
    ord p n = half (n/p) + ord p (n/p) := by
  by_cases h : p ≤ n
  · rw [ord, dite_eq_left ⟨hp,h⟩]
  · rw [zero (by omega : n<p),Nat.div_eq_of_lt (by omega : n<p),zero (by omega : 0<p)]
    rfl

theorem mono {p q n m : Nat} (hp : 1 < p) (pq : p ≤ q) (nm : n ≤ m) :
    ord q n ≤ ord p m := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases h : q ≤ n
    · have le : n/q ≤ m/p :=
        Nat.le_trans (Nat.div_le_div_right nm) (Nat.div_le_div_left pq (by omega))
      rw [recEq (show 1 < q by omega) n,recEq hp m]
      exact Nat.add_le_add (by unfold half; omega) (ih _ (Nat.div_lt_self (by omega) hp) le)
    · rw [zero (by omega : n < q)]; omega

/-- An integral version of the ordinary factorial bound for valuations. -/
theorem size {p n : Nat} (hp : 1 < p) (hn : 0 < n) :
    (p-1)*ord p n ≤ n-1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ≤ n
    · have t := Nat.div_pos h (show 0<p by omega)
      have a := ih (n/p) (Nat.div_lt_self hn hp) t
      have b := Nat.mul_le_mul_left (p-1) (show half (n/p) ≤ n/p by unfold half; omega)
      have c := Nat.mul_div_le n p
      have d := Nat.le_mul_of_pos_left (n/p) (by omega : 0<p)
      rw [Nat.sub_mul _ _ (n/p),Nat.one_mul] at b
      rw [recEq hp n,Nat.mul_add]
      omega
    · rw [zero (by omega : n<p),Nat.mul_zero]; omega

/-- Dilation by 2k+1 supplies k+1 copies of the original order. Each
    multiple beyond the first in the first layer supplies k more. -/
theorem dilate {q : Nat} (hq : 1 < q) (n k : Nat) :
    (k+1)*ord q n + k*(half (n/q)-1) ≤ ord q ((2*k+1)*n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases le : q ≤ n
    · let t := n/q
      let u := (2*k+1)*n/q
      have ht : 0 < t := Nat.div_pos le (by omega)
      have hu : (2*k+1)*t ≤ u := by
        apply (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self n q)
      have aux := ih t (Nat.div_lt_self (by omega) hq)
      have recBound := mono hq (Nat.le_refl q) hu
      have layer : (k+1)*half t + k*(half t-1) ≤ half u := by
        have bound : 2*half t ≤ t+1 := by unfold half; omega
        have h := Nat.mul_le_mul_left (2*k+1) bound
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2,Nat.add_mul,Nat.one_mul,
          Nat.mul_assoc] at h
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
        have hpos : 1 ≤ half t := by unfold half; omega
        have g := Nat.mul_le_mul_left k hpos
        rw [Nat.mul_one] at g
        change _ ≤ (u+1)/2
        omega
      rw [recEq hq n,recEq hq ((2*k+1)*n),Nat.mul_add]
      change (k+1)*half t + (k+1)*ord q t + k*(half t-1) ≤ half u + ord q u
      omega
    · rw [zero (by omega : n<q),Nat.div_eq_of_lt (by omega : n<q)]
      simp [half]

/-- For odd q < p, the q-order of u!! dominates the number of copies
    demanded by the p-order of u!!. -/
theorem compare {q p : Nat} (hq : 3 ≤ q) (hp : 1 < p) (u : Nat) :
    ord p u * ord q p ≤ ord q u := by
  by_cases high : p < q
  · rw [zero high,Nat.mul_zero]; omega
  have hq' : 1 < q := by omega
  by_cases small : u < p
  · rw [zero small,Nat.zero_mul]; omega
  by_cases few : ord q p ≤ 1
  · have a := Nat.mul_le_mul_left (ord p u) few
    rw [Nat.mul_one] at a
    exact Nat.le_trans a (mono hq' (by omega) (Nat.le_refl _))
  have many : 2 ≤ half (p/q) := by
    apply Nat.le_of_not_gt
    intro bad
    have h : p/q < q := by unfold half at bad; omega
    rw [recEq hq' p,zero h] at few
    omega
  let t := u/p
  let k := half t-1
  have ht : 0 < t := Nat.div_pos (by omega) (by omega)
  have eq : half t = k+1 := by unfold k half; omega
  have lim : (2*k+1)*p ≤ u :=
    (Nat.le_div_iff_mul_le (by omega : 0<p)).mp (show 2*k+1 ≤ t by unfold k half; omega)
  have a := size hp ht
  have b := size hq' (by omega : 0<p)
  have b2 := Nat.le_trans (Nat.mul_le_mul_right (ord q p) (by omega : 2 ≤ q-1)) b
  have z := Nat.le_trans (Nat.mul_le_mul_right (ord p t) b2) a
  rw [Nat.mul_assoc,Nat.mul_comm (ord q p)] at z
  have more : ord p t * ord q p ≤ k := by unfold k half; omega
  have extra : k ≤ k*(half (p/q)-1) := Nat.le_mul_of_pos_right _ (by omega)
  have h := Nat.le_trans (dilate hq' p k) (mono hq' (Nat.le_refl _) lim)
  rw [recEq hp u, Nat.add_mul]
  change half t * ord q p + ord p t * ord q p ≤ _
  rw [eq]
  omega

end DoubleFactorial.Odd.Rank


