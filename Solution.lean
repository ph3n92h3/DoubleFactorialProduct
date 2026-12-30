import Bounded
import Even

namespace DoubleFactorial

theorem evenCase (input : HickersonBound) : NoLongBlocks 0 := by
  intro a b d ha hab pa pb hd e
  obtain ⟨A, rfl⟩ : ∃ A, a = 2*A := ⟨a/2, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = 2*B := ⟨b/2, by omega⟩
  have small := evenBound input ha hab hd e
  exact boundedBlocks ha (by omega) hab hd e

/-- The residue only depends on the starting index modulo m. -/
theorem residue (b d m : Nat) : block (b % m) d % m = block b d % m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [block, block, Nat.mul_mod, ih, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, ← Nat.mul_mod]

def InRange (a d : Nat) : Prop :=
  (d = 2 ∧ a < 128000000) ∨ (3 ≤ d ∧ d ≤ 32 ∧ a < 8000000)

/-- Remaining analytic obligation, including the short-index length check. -/
def OddCutoff : Prop :=
  ∀ a b d, 2 ≤ a → a ≤ b → a%2 = 1 → b%2 = 1 → 2 ≤ d → d < a/2 →
    df a = block b d → InRange a d

/-- Remaining finite obligation. For each target, one modulus suffices.
    No primality hypothesis is needed for this implication. -/
def ModularExclusion : Prop :=
  ∀ a d, 2 ≤ a → a%2 = 1 → d < a/2 → InRange a d →
    (a = 13 ∧ d = 5) ∨ (∃ m, 0 < m ∧ ∀ x, x < m → df a % m ≠ block x d % m)

theorem lastCandidate {b : Nat} (hb : 13 ≤ b) : df 13 ≠ block b 5 :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (show df 13 < block 13 5 by decide +kernel)
    (blockMono hb 5))

theorem oddCase (cut : OddCutoff) (sieve : ModularExclusion) : NoLongBlocks 1 := by
  intro a b d ha hab pa pb hd e
  have hl := lengthBound ha hab (by omega) e
  have range := cut a b d ha hab pa pb hd hl e
  rcases sieve a d ha pa hl range with ⟨rfl, rfl⟩ | ⟨m, hm, miss⟩
  · exact lastCandidate hab e
  · exact miss (b%m) (Nat.mod_lt _ hm) (by rw [e, residue])

theorem conditionalClassification (hickerson : HickersonBound)
    (cut : OddCutoff) (sieve : ModularExclusion) : Classification :=
  reduction.mpr ⟨evenCase hickerson, oddCase cut sieve⟩

theorem recurrence {a b : Nat} (h : df a = b+2) : df (b+2) = df a * df b := by
  rw [df, h]

end DoubleFactorial

#print axioms DoubleFactorial.bounded
#print axioms DoubleFactorial.lengthBound
#print axioms DoubleFactorial.conditionalClassification
#print DoubleFactorial.Classification
