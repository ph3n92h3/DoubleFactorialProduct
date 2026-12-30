import Certificate

namespace DoubleFactorial

theorem blockPos (b d : Nat) : 0 < block b d := by
  induction d with
  | zero => simp [block]
  | succ d ih => exact Nat.mul_pos (by omega) ih

theorem blockStrict {b c : Nat} (h : b < c) {d : Nat} (hd : 1 ≤ d) :
    block b d < block c d := by
  cases d with
  | zero => omega
  | succ d =>
    rw [block, block]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (show b + 2*(d+1) < c + 2*(d+1) by omega) (blockPos b d))
      (Nat.mul_le_mul_left _ (blockMono (Nat.le_of_lt h) d))

theorem lengthBound {a b d : Nat} (ha : 2 ≤ a) (hab : a ≤ b) (hd : 1 ≤ d)
    (e : df a = block b d) : d < a / 2 := by
  let r := a % 2
  have hr : r < b := by unfold r; omega
  have h : df r = 1 := by
    rcases (show r = 0 ∨ r = 1 by unfold r; omega) with h | h <;> rw [h] <;> decide
  apply Nat.lt_of_not_ge
  intro hge
  have hm := mono (show a ≤ r + 2*d by unfold r; omega)
  rw [split, h, Nat.mul_one, e] at hm
  exact (Nat.not_le_of_lt (blockStrict hr hd)) hm

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem evenValue (n : Nat) : df (2*n) = 2^n * fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ, df, ih, fact, Nat.pow_succ, ← Nat.mul_succ, Nat.succ_eq_add_one]
    ac_rfl

/-- The sorted-list upper bound in Hickerson.Final.maximal_solution.
    The head is written separately to avoid any default for an empty list. -/
def HickersonBound : Prop :=
  ∀ (n b : Nat) (xs : List Nat), fact n = ((b :: xs).map fact).prod →
    (b :: xs).Pairwise (· ≥ ·) → b < n - 1 →
    (∀ u ∈ b :: xs, 1 < u) → n ≤ 16

theorem twos (n : Nat) : ((List.replicate n 2).map fact).prod = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, Nat.pow_succ, Nat.mul_comm]
    rfl

theorem sortedTwos (n : Nat) : (List.replicate n 2).Pairwise (· ≥ ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun x hx => by have := (List.mem_replicate.mp hx).2; omega, ih⟩

theorem evenBound (input : HickersonBound) {A B d : Nat}
    (ha : 2 ≤ 2*A) (hab : 2*A ≤ 2*B) (hd : 2 ≤ d) (e : df (2*A) = block (2*B) d) :
    2*A ≤ 32 := by
  have h := lengthBound ha hab (by omega) e
  have hdA : d < A := by omega
  let k := A-d
  have ek : A+B = B+d+k := by unfold k; omega
  have eqn : df (2*(B+d)) = df (2*A) * df (2*B) := by
    rw [Nat.mul_add, split, e]
  rw [evenValue, evenValue, evenValue] at eqn
  have ef : fact (B+d) = fact B * (fact A * 2^k) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(B+d) by exact Nat.pow_pos (by decide))
    rw [eqn]
    have hp : 2^A * 2^B = 2^(B+d) * 2^k := by rw [← Nat.pow_add, ek, Nat.pow_add]
    calc
      _ = (2^A * 2^B) * (fact A * fact B) := by ac_rfl
      _ = _ := by rw [hp]; ac_rfl
  have hs : ∀ u ∈ List.replicate k 2, u = 2 :=
    fun u hu => (List.mem_replicate.mp hu).2
  have upper : B+d ≤ 16 := by
    apply input (B+d) B (A :: List.replicate k 2)
    · simpa only [List.map_cons, List.prod_cons, twos] using ef
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, sortedTwos k⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · omega
        · have := hs x hx; omega
      · intro x hx
        have := hs x hx
        omega
    · omega
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · omega
      rcases List.mem_cons.mp hx with hx | hx
      · omega
      have := hs x hx
      omega
  omega

end DoubleFactorial
#print axioms DoubleFactorial.evenBound

