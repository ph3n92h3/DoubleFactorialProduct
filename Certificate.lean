import Reduction

namespace DoubleFactorial

theorem blockMono {b c : Nat} (h : b ≤ c) (d : Nat) : block b d ≤ block c d := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    rw [block, block]
    exact Nat.mul_le_mul (by omega) ih

theorem lengthMono (a : Nat) {d e : Nat} (h : d ≤ e) : block a d ≤ block a e := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [block]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by omega))

/-- A witness x brackets W strictly between two consecutive values of
    block at the current length. The terminal check handles all longer lengths. -/
def gaps (a w d : Nat) : List Nat → Bool
  | [] => decide (w < block a d)
  | x :: xs => decide (block x d < w) && decide (w < block (x+1) d) &&
      gaps a w (d+1) xs

theorem gapsSound {a w b e : Nat} (hab : a ≤ b) (d : Nat) (xs : List Nat)
    (ok : gaps a w d xs = true) (he : d ≤ e) : w ≠ block b e := by
  induction xs generalizing d with
  | nil =>
    simp [gaps] at ok
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ok
      (Nat.le_trans (lengthMono a he) (blockMono hab e)))
  | cons x xs ih =>
    simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases Nat.eq_or_lt_of_le he with h | h
    · subst e
      by_cases le : b ≤ x
      · exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (blockMono le d) ok.1.1)
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ok.1.2 (blockMono (by omega) d))
    · exact ih (d+1) ok.2 h

def checks (a : Nat) : List (List Nat) → Bool
  | [] => true
  | xs :: rest => gaps a (df a) 2 xs && checks (a+1) rest

theorem checksSound (lo : Nat) (rows : List (List Nat)) (ok : checks lo rows = true)
    {a b d : Nat} (ha : lo ≤ a) (hi : a < lo + rows.length)
    (hab : a ≤ b) (hd : 2 ≤ d) : df a ≠ block b d := by
  induction rows generalizing lo with
  | nil => simp at hi; omega
  | cons xs rest ih =>
    simp only [checks, Bool.and_eq_true] at ok
    simp only [List.length_cons] at hi
    rcases Nat.eq_or_lt_of_le ha with h | h
    · subst lo
      exact gapsSound hab 2 xs ok.1 hd
    · exact ih (lo+1) ok.2 h (by omega)

end DoubleFactorial
