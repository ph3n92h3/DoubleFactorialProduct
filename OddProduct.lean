import Reduction

namespace DoubleFactorial.Odd

def chain : Nat → List Nat → Prop
  | _, [] => True
  | b, x::xs => 3 ≤ x ∧ x % 2 = 1 ∧ x ≤ b ∧ chain x xs

def value (xs : List Nat) := (xs.map df).prod

/-- The first entry b is the greatest factor index. Repetitions are allowed. -/
def Solution (c b : Nat) (xs : List Nat) : Prop :=
  3 ≤ b ∧ b%2 = 1 ∧ c%2 = 1 ∧ b+4 ≤ c ∧ xs ≠ [] ∧ chain b xs ∧
    df c = df b * value xs

def Represents (b d : Nat) (xs : List Nat) : Prop :=
  3 ≤ b ∧ b%2 = 1 ∧ 2 ≤ d ∧ xs ≠ [] ∧ chain b xs ∧
    block b d = value xs

theorem cancel (c b : Nat) (xs : List Nat) :
    Solution c b xs ↔ ∃ d, c = b+2*d ∧ Represents b d xs := by
  constructor
  · rintro ⟨hb,pb,pc,gap,ne,sort,eqn⟩
    have ec : c = b + 2*((c-b)/2) := by omega
    refine ⟨(c-b)/2, ec, hb, pb, by omega, ne, sort, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (pos b)
    rw [← split, ← ec, eqn, Nat.mul_comm]
  · rintro ⟨d,rfl,hb,pb,hd,ne,sort,eqn⟩
    exact ⟨hb,pb,by omega,by omega,ne,sort,by rw [split,eqn,Nat.mul_comm]⟩

theorem example27 : Solution 27 23 [5,5,3] := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,
    by simp [chain], by decide +kernel⟩

theorem positive (xs : List Nat) : 0 < value xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons x xs ih => exact Nat.mul_pos (pos x) ih

private theorem peel {w b x : Nat} {xs : List Nat} (hw : w ≤ 675)
    (ch : chain b (x::xs)) (eqn : value (x::xs) = w) :
    3 ≤ x ∧ x ≤ b ∧ chain x xs ∧ (x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9) ∧
      df x * value xs = w := by
  change df x * value xs = w at eqn
  obtain ⟨hx,px,hb,t⟩ := ch
  have hle := Nat.le_mul_of_pos_right (df x) (positive xs)
  have lt : x < 10 := by
    apply Nat.lt_of_not_ge
    intro g
    have h := mono g
    have h10 : df 10 = 3840 := by decide +kernel
    omega
  exact ⟨hx,hb,t,by omega,eqn⟩

private theorem unit {b : Nat} {xs : List Nat} (ch : chain b xs)
    (e : value xs = 1) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := (peel (by decide) ch e).1
    have p := Nat.le_mul_of_pos_right (df x) (positive xs)
    have := lower x
    change df x * value xs = 1 at e
    omega

private theorem threes {xs : List Nat} (ch : chain 3 xs) :
    value xs ≠ 225 ∧ value xs ≠ 15 ∧ value xs ≠ 5 := by
  induction xs with
  | nil => change 1 ≠ 225 ∧ 1 ≠ 15 ∧ 1 ≠ 5; decide
  | cons x xs ih =>
    obtain ⟨h,_,le,t⟩ := ch
    have : x = 3 := by omega
    subst x
    specialize ih t
    change 3 * value xs ≠ 225 ∧ 3 * value xs ≠ 15 ∧ 3 * value xs ≠ 5
    have h75 : value xs ≠ 75 := by
      cases xs with
      | nil => change 1 ≠ 75; decide
      | cons y ys =>
        obtain ⟨hl,_,hu,ty⟩ := t
        have : y = 3 := by omega
        subst y
        change 3 * value ys ≠ 75
        cases ys with
        | nil => change 3 * 1 ≠ 75; decide
        | cons z zs =>
          obtain ⟨hl,_,hu,_⟩ := ty
          have : z = 3 := by omega
          subst z
          change 3 * (3 * value zs) ≠ 75
          omega
    omega

theorem unique675 {b : Nat} {xs : List Nat} (ch : chain b xs)
    (e : value xs = 675) : xs = [5,5,3] := by
  cases xs with
  | nil => change 1 = 675 at e; omega
  | cons x xs =>
    obtain ⟨_,_,t,h,hx⟩ := peel (by decide) ch e
    rcases h with rfl|rfl|rfl|rfl
    · change 3 * value xs = 675 at hx
      have := threes t
      omega
    · change 15 * value xs = 675 at hx
      cases xs with
      | nil => change 15 * 1 = 675 at hx; omega
      | cons y ys =>
        obtain ⟨_,le,ty,h,hy⟩ := peel (w:=45) (by decide) t (by omega)
        rcases h with rfl|rfl|rfl|rfl
        · change 3 * value ys = 45 at hy
          have := threes ty
          omega
        · change 15 * value ys = 45 at hy
          cases ys with
          | nil => change 15 * 1 = 45 at hy; omega
          | cons z zs =>
            obtain ⟨hl,_,tz,_,hz⟩ := peel (w:=3) (by decide) ty (by omega)
            have := lower z
            have := Nat.le_mul_of_pos_right (df z) (positive zs)
            have : z = 3 := by omega
            subst z
            change 3 * value zs = 3 at hz
            rw [unit tz (by omega)]
        · omega
        · omega
    · change 105 * value xs = 675 at hx; omega
    · change 945 * value xs = 675 at hx; omega

def Classification : Prop :=
  ∀ c b xs, Solution c b xs ↔ c = 27 ∧ b = 23 ∧ xs = [5,5,3]

theorem reduction : Classification ↔
    ∀ b d xs, Represents b d xs → b = 23 ∧ d = 2 := by
  constructor
  · intro h b d xs rep
    have sol := (cancel _ _ _).mpr ⟨d,rfl,rep⟩
    have := (h _ _ _).mp sol
    omega
  · intro h c b xs
    constructor
    · intro sol
      obtain ⟨d,rfl,rep⟩ := (cancel _ _ _).mp sol
      obtain ⟨rfl,rfl⟩ := h b d xs rep
      obtain ⟨_,_,_,_,ch,e⟩ := rep
      have w : block 23 2 = 675 := by decide +kernel
      exact ⟨rfl,rfl,unique675 ch (e.symm.trans w)⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact example27

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.reduction
