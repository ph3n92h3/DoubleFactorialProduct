import OddSlots
import OddProduct

namespace DoubleFactorial.Odd.Cover

/-- Number of odd multiples of q up to n for odd q. -/
def count (n q : Nat) := (n/q + 1)/2

/-- Eleven terms suffice below 100000. Only the divisibility direction is needed. -/
def powers (n p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => powers n p k + count n (p^(k+1))

def V (p i : Nat) := powers (2*i+1) p 11

theorem monoPowers {n m p q : Nat} (le : n ≤ m) (pq : q ≤ p) (pos : 0 < q) (k : Nat) :
    powers n p k ≤ powers m q k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have e := Nat.le_trans (Nat.div_le_div_right (c:=p^(k+1)) le)
      (Nat.div_le_div_left (Nat.pow_le_pow_left pq (k+1)) (Nat.pow_pos pos))
    rw [powers,powers.eq_2 m q k]
    apply Nat.add_le_add ih
    unfold count
    omega

theorem monoV {i j p : Nat} (pos : 0 < p) (le : i ≤ j) : V p i ≤ V p j :=
  monoPowers (by omega) (Nat.le_refl _) pos _

private theorem countStep {n q : Nat} (odd : n%2=1) (oq : q%2=1)
    (gt : count n q < count (n+2) q) :
    count (n+2) q ≤ count n q + 1 ∧ q ∣ n+2 := by
  let a := 2*count n q + 1
  have z : 0 < q := by omega
  have low : n < a*q := (Nat.div_lt_iff_lt_mul z).mp (by unfold a count; omega)
  have high : a*q ≤ n+2 := (Nat.le_div_iff_mul_le z).mp (by
    unfold a count
    unfold count at gt
    omega)
  have par : a*q%2=1 := by
    rw [Nat.mul_mod, oq, show a%2=1 by unfold a; omega]
  have e : n+2=a*q := by omega
  refine ⟨?_, ⟨a,by rw [e,Nat.mul_comm]⟩⟩
  change ((n+2)/q + 1)/2 ≤ count n q + 1
  rw [e,Nat.mul_div_cancel _ z]
  unfold a
  omega

private theorem oddPower {p : Nat} (o : p%2 = 1) (k : Nat) : p^k%2=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih,o]

private theorem changeOrder {n p : Nat} (odd : n%2 = 1) (op : p%2=1) (k : Nat) :
    powers (n+2) p k - powers n p k ≤ k ∧
    p^(powers (n+2) p k - powers n p k) ∣ n+2 := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.one_dvd _⟩
  | succ k ih =>
    rw [powers,powers.eq_2 n p k]
    by_cases inc : count n (p^(k+1)) < count (n+2) (p^(k+1))
    · obtain ⟨b,d⟩ := countStep odd (oddPower op _) inc
      have e : powers (n+2) p k + count (n+2) (p^(k+1)) -
          (powers n p k + count n (p^(k+1))) ≤ k+1 := by omega
      exact ⟨e,Nat.dvd_trans (Nat.pow_dvd_pow p e) d⟩
    · refine ⟨by omega,Nat.dvd_trans (Nat.pow_dvd_pow p ?_) ih.2⟩
      omega

theorem singleDiv {p : Nat} (hp : 1 < p) (o : p%2=1) (i : Nat) :
    p^(V p i) ∣ df (2*i+1) := by
  induction i with
  | zero =>
    have z : ∀ k, powers 1 p k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [powers,ih,count,Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) hp)]
    change p^(powers 1 p 11) ∣ df 1
    rw [z,Nat.pow_zero]
    exact Nat.one_dvd _
  | succ i ih =>
    have inc := (changeOrder (n:=2*i+1) (by omega) o 11).2
    have e := Nat.mul_dvd_mul inc ih
    unfold V at *
    rw [← Nat.pow_add, Nat.sub_add_cancel (monoPowers (by omega) (Nat.le_refl p)
        (by omega) 11), ← df] at e
    rw [show 2*(i+1)+1=2*i+1+2 by omega]
    exact e

def sumBy (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => f (x/2) + sumBy f xs

def T (p : Nat) (xs : List Nat) := sumBy (V p) xs

theorem totalDiv {p b : Nat} {xs : List Nat} (hp : 1 < p) (o : p%2=1)
    (ch : chain b xs) : p^(T p xs) ∣ value xs := by
  induction xs generalizing b with
  | nil => exact Nat.one_dvd _
  | cons x xs ih =>
    obtain ⟨_,odd,_,tail⟩ := ch
    change p^(V p (x/2) + T p xs) ∣ df x * value xs
    rw [Nat.pow_add]
    have div := singleDiv hp o (x/2)
    rw [show 2*(x/2)+1=x by omega] at div
    exact Nat.mul_dvd_mul div (ih tail)

theorem T5le (xs : List Nat) : T 5 xs ≤ T 3 xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (monoPowers (Nat.le_refl _) (by decide : 3 ≤ 5) (by decide) 11) ih

theorem headBound {p m r : Nat} (hp : 0 < p) (h : r ≤ m/2) (xs : List Nat) :
    V p r ≤ T p (m::xs) := Nat.le_trans (monoV hp h) (Nat.le_add_right _ _)

end DoubleFactorial.Odd.Cover

