import OddClassification

namespace DoubleFactorial

private theorem strictStep : ∀ n, df (n+1) < df (n+2)
  | 0 => by decide
  | n+1 => by
    change (n+2)*df n < (n+3)*df (n+1)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (pos n))
      (Nat.mul_le_mul_left _ (mono (by omega)))

theorem strict {a b : Nat} (ha : 1 ≤ a) (h : a < b) : df a < df b := by
  cases a with
  | zero => omega
  | succ a => exact Nat.lt_of_lt_of_le (strictStep a) (mono (by omega))

theorem unitEquivalent {b c : Nat} : df c = df b ↔ c = b ∨ (c ≤ 1 ∧ b ≤ 1) := by
  constructor
  · intro h
    by_cases u : c ≤ 1
    · right
      have v : df c = 1 := by
        rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> rfl
      have := lower b
      omega
    by_cases v : b ≤ 1
    · have w : df b = 1 := by
        rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> rfl
      have := lower c
      omega
    left
    rcases Nat.lt_trichotomy c b with lt|eq|gt
    · exact False.elim (Nat.ne_of_lt (strict (by omega) lt) h)
    · exact eq
    · exact False.elim (Nat.ne_of_lt (strict (by omega) gt) h.symm)
  · rintro (rfl | ⟨hc,hb⟩)
    · rfl
    · rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
        rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> rfl

/-- The smaller factor is written first. Both unit indices 0 and 1 are allowed. -/
def Families (a b c : Nat) : Prop :=
  (a ≤ 1 ∧ (c = b ∨ (c ≤ 1 ∧ b ≤ 1))) ∨ (4 ≤ a ∧ c = b+2 ∧ c = df a)

theorem familiesIff {a b c : Nat} (ord : a ≤ b)
    (elim : 2 ≤ a → df c = df a * df b → c = b+2 ∧ c = df a) :
    df c = df a * df b ↔ Families a b c := by
  constructor
  · intro e
    by_cases small : a ≤ 1
    · have one : df a = 1 := by
        rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> rfl
      rw [one,Nat.one_mul] at e
      exact Or.inl ⟨small,unitEquivalent.mp e⟩
    obtain ⟨h,g⟩ := elim (by omega) e
    refine Or.inr ⟨?_,h,g⟩
    by_cases low : a ≤ 3
    · have := mono low
      have : df 3 = 3 := rfl
      omega
    · omega
  · rintro (⟨ha,eq⟩ | ⟨_,rfl,eq⟩)
    · have one : df a = 1 := by
        rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> rfl
      rw [one,Nat.one_mul]
      exact unitEquivalent.mpr eq
    · exact recurrence eq.symm

theorem twoSmall {a b c : Nat} (ord : a ≤ b) (small : a ≤ 256) :
    df c = df a * df b ↔ Families a b c :=
  familiesIff ord (fun h e => bounded h small ord e)

namespace Odd

/-- Nonunits in nonincreasing order. The first alternative is the recurrence. -/
def Families (c b : Nat) (xs : List Nat) : Prop :=
  (c = b+2 ∧ c = value xs) ∨ (c = 27 ∧ b = 23 ∧ xs = [5,5,3])

theorem allIff {c b : Nat} {xs : List Nat}
    (hb : 3 ≤ b) (pb : b%2 = 1) (pc : c%2 = 1) (ne : xs ≠ []) (ch : chain b xs)
    (elim : Solution c b xs → c = 27 ∧ b = 23 ∧ xs = [5,5,3]) :
    df c = df b * value xs ↔ Families c b xs := by
  constructor
  · intro e
    have big : 1 < value xs := by
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have := ch.1
        have := lower x
        have := Nat.le_mul_of_pos_right (df x) (positive xs)
        change 1 < df x * value xs
        omega
    have lt : b < c := by
      apply Nat.lt_of_not_ge
      intro le
      have h := Nat.mul_lt_mul_of_pos_left big (pos b)
      rw [Nat.mul_one,← e] at h
      exact Nat.not_le_of_lt h (mono le)
    by_cases g : c = b+2
    · subst c
      rw [df,Nat.mul_comm _ (value xs)] at e
      exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_right (pos b) e⟩
    · exact Or.inr (elim ⟨hb,pb,pc,by omega,ne,ch,e⟩)
  · rintro (⟨rfl,eq⟩ | ⟨rfl,rfl,rfl⟩)
    · rw [df,eq,Nat.mul_comm]
    · exact example27.2.2.2.2.2.2

theorem allSmallOrSmooth {c b : Nat} {xs : List Nat}
    (hb : 3 ≤ b) (pb : b%2 = 1) (pc : c%2 = 1) (ne : xs ≠ []) (ch : chain b xs)
    (range : c < 65536 ∨ chain 5 xs) :
    df c = df b * value xs ↔ Families c b xs := by
  apply allIff hb pb pc ne ch
  rcases range with small|smooth
  · exact (classifySmall small).mp
  · exact (classifySmooth smooth).mp

theorem allConditional (estimate : AnalyticEstimate) (cover : TableCoverage)
    {c b : Nat} {xs : List Nat}
    (hb : 3 ≤ b) (pb : b%2 = 1) (pc : c%2 = 1) (ne : xs ≠ []) (ch : chain b xs) :
    df c = df b * value xs ↔ Families c b xs :=
  allIff hb pb pc ne ch ((classify estimate cover) _ _ _).mp

end Odd

theorem twoConditional (even : HickersonBound) (estimate : Odd.AnalyticEstimate)
    (cover : Odd.TableCoverage) {a b c : Nat} (ord : a ≤ b) :
    df c = df a * df b ↔ Families a b c :=
  familiesIff ord (fun h => Odd.twoFactor even (Odd.classify estimate cover) _ _ _ h ord)

end DoubleFactorial

#print axioms DoubleFactorial.twoSmall
#print axioms DoubleFactorial.Odd.allSmallOrSmooth
#print axioms DoubleFactorial.Odd.allConditional
#print axioms DoubleFactorial.twoConditional
