import Init

/-! Reduction of double factorial identities to blocks of step two. -/
namespace DoubleFactorial

def df : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * df n

theorem pos : ∀ n, 0 < df n
  | 0 | 1 => by decide
  | n + 2 => Nat.mul_pos (by omega) (pos n)

theorem lower (n : Nat) : n ≤ df n := by
  match n with
  | 0 | 1 => decide
  | n + 2 => exact Nat.le_mul_of_pos_right _ (pos n)

theorem step : ∀ n, df (n + 1) ≤ df (n + 2)
  | 0 => by decide
  | n + 1 => by
    change (n+2) * df n ≤ (n+3) * df (n+1)
    exact Nat.mul_le_mul (by omega) (by
      cases n with
      | zero => decide
      | succ k => exact step k)

theorem mono {a b : Nat} (h : a ≤ b) : df a ≤ df b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    refine Nat.le_trans ih ?_

    cases k with
    | zero => decide
    | succ k => exact step k

theorem parity : ∀ n, 1 ≤ n → df n % 2 = n % 2
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    rw [df, Nat.mul_mod, parity (n+1) (by omega)]
    have e : (n+3)%2 = (n+1)%2 := by omega
    rw [e]
    rcases (show (n+1)%2 = 0 ∨ (n+1)%2 = 1 by omega) with h | h <;> rw [h] <;> decide

def block (b : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => (b + 2 * (d+1)) * block b d

theorem split (b d : Nat) : df (b + 2*d) = block b d * df b := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    rw [block, Nat.mul_succ, ← Nat.add_assoc, df, ih, Nat.mul_assoc]

theorem block_parity (b d : Nat) : block b (d+1) % 2 = b % 2 := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    rw [block, Nat.mul_mod, ih]
    rw [show (b+2*(d+1+1))%2 = b%2 by omega]
    rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with h | h <;> rw [h] <;> decide

theorem larger {a b c : Nat} (ha : 2 ≤ a) (eqn : df c = df a * df b) : b < c := by
  have hp := pos b
  have h := Nat.mul_le_mul_right (df b) (Nat.le_trans ha (lower a))
  exact Nat.lt_of_not_ge fun e => by have := mono e; omega

theorem cancel {a b c : Nat} (ha : 2 ≤ a) (eqn : df c = df a * df b)
    (par : c % 2 = b % 2) :
    ∃ d, 1 ≤ d ∧ c = b + 2*d ∧ df a = block b d ∧ a % 2 = b % 2 := by
  have h := larger ha eqn
  let d := (c-b)/2
  have hd : 1 ≤ d := by unfold d; omega
  have ec : c = b+2*d := by unfold d; omega
  rw [ec, split] at eqn
  have e := Nat.eq_of_mul_eq_mul_right (pos b) eqn.symm
  refine ⟨d, hd, ec, e, ?_⟩
  rw [← parity a (by omega), e]
  generalize d = j at hd ⊢
  cases j with
  | zero => omega
  | succ d => exact block_parity b d

theorem reduce {a b c : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    (eqn : df c = df a * df b) :
    a % 2 = b % 2 ∧ ∃ d, 1 ≤ d ∧ c = b + 2*d ∧ df a = block b d := by
  have hc := larger ha eqn
  have ep : c % 2 = a % 2 * (b % 2) % 2 := by
    rw [← parity c (by omega), eqn, Nat.mul_mod, parity a (by omega), parity b (by omega)]
  have e : c % 2 = b % 2 := by
    by_cases p : a%2 = 0
    · rw [p] at ep
      obtain ⟨_, _, _, _, h⟩ := cancel (a := b) (b := a) (c := c) (by omega)
        (by rw [eqn, Nat.mul_comm]) (by simpa [p] using ep)
      omega
    · rw [show a%2 = 1 by omega] at ep
      simpa using ep
  obtain ⟨d, hd, ec, h, par⟩ := cancel ha eqn e
  exact ⟨par, d, hd, ec, h⟩

def NoLongBlocks (r : Nat) : Prop :=
  ∀ a b d, 2 ≤ a → a ≤ b → a % 2 = r → b % 2 = r → 2 ≤ d → df a ≠ block b d

def Classification : Prop :=
  ∀ a b c, 2 ≤ a → a ≤ b → df c = df a * df b → c = b + 2 ∧ c = df a

theorem reduction : Classification ↔ NoLongBlocks 0 ∧ NoLongBlocks 1 := by
  constructor
  · intro h
    have aux : ∀ r, NoLongBlocks r := by
      intro r a b d ha hab _ _ hd e
      have hc := h a b (b+2*d) ha hab (by rw [split, e])
      omega
    exact ⟨aux 0, aux 1⟩
  · rintro ⟨even, odd⟩ a b c ha hab eqn
    obtain ⟨par, d, hd, ec, e⟩ := reduce ha hab eqn
    have h : d = 1 := by
      apply Classical.byContradiction
      intro ne
      rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with p | p
      · exact even a b d ha hab p (by omega) (by omega) e
      · exact odd a b d ha hab p (by omega) (by omega) e
    subst d
    simp [block] at e ec
    omega

end DoubleFactorial
#print axioms DoubleFactorial.reduction


