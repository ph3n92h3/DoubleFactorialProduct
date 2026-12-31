import OddProduct

/-! A divisor shared by a range of blocks forces a large residual factor. -/
namespace DoubleFactorial.Odd

theorem nested {u v : Nat} (pu : u%2 = 1) (pv : v%2 = 1) (uv : u ≤ v) :
    df u ∣ df v := by
  have e : v = u + 2*((v-u)/2) := by omega
  rw [e, split]
  exact Nat.dvd_mul_left _ _

theorem element {u v : Nat} (pu : u%2 = 1) (pv : v%2 = 1) (uv : u ≤ v) :
    u ∣ df v := by
  apply Nat.dvd_trans _ (nested pu pv uv)
  match u with
  | 0 => omega
  | 1 => exact Nat.one_dvd _
  | x+2 => rw [df]; exact Nat.dvd_mul_right _ _

private theorem coprimeChain {q z b : Nat} {xs : List Nat} (ch : chain b xs)
    (hz : b ≤ z) (pz : z%2 = 1) (cp : q.Coprime (df z)) : q.Coprime (value xs) := by
  induction xs generalizing b with
  | nil => exact Nat.coprime_one_right _
  | cons x xs ih =>
    obtain ⟨_,px,xb,t⟩ := ch
    have xz := Nat.le_trans xb hz
    exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (nested px pz xz) cp)
      (ih t xz)

theorem forced {q z b : Nat} {xs : List Nat} (ch : chain b xs) (pz : z%2 = 1)
    (cp : q.Coprime (df z)) (big : 1 < q) (div : q ∣ value xs) :
    z < b ∧ df (z+2) ∣ value xs := by
  cases xs with
  | nil => have := Nat.dvd_one.mp div; omega
  | cons x xs =>
    obtain ⟨hx,px,xb,t⟩ := ch
    have lt : z < x := by
      apply Nat.lt_of_not_ge
      intro xz
      have h : chain x (x::xs) := ⟨hx,px,Nat.le_refl _,t⟩
      have := (coprimeChain h xz pz cp).eq_one_of_dvd div
      omega
    exact ⟨by omega, Nat.dvd_mul_right_of_dvd (nested (by omega) px (by omega)) _⟩

theorem reject245 {xs : List Nat} (h : Represents 241 2 xs) : False := by
  obtain ⟨_,_,_,_,ch,eqn⟩ := h
  have e : value xs = 59535 := eqn.symm.trans (by decide +kernel)
  have force7 : ∀ (b : Nat) (ys : List Nat), chain b ys → 7 ∣ value ys →
      5 < b ∧ df 7 ∣ value ys :=
    fun _ _ t d => forced t (by decide : 5%2 = 1) (by decide +kernel) (by decide) d
  cases xs with
  | nil => change 1 = 59535 at e; omega
  | cons x xs =>
    obtain ⟨hx,px,_,t⟩ := ch
    have h : chain x (x::xs) := ⟨hx,px,Nat.le_refl _,t⟩
    have low := (force7 x _ h (by rw [e]; decide)).1
    have high : x < 11 := by
      apply Nat.lt_of_not_ge
      intro ge
      have dvd : df 11 ∣ value (x::xs) :=
        Nat.dvd_mul_right_of_dvd (nested (by decide) px ge) _
      rw [e] at dvd
      exact (by decide +kernel : ¬ df 11 ∣ 59535) dvd
    change df x * value xs = 59535 at e
    rcases (show x = 7 ∨ x = 9 by omega) with rfl | rfl
    · change 105 * value xs = 59535 at e
      have f := (force7 _ xs t (by omega)).2
      change 105 ∣ value xs at f
      omega
    · change 945 * value xs = 59535 at e
      have f := (force7 _ xs t (by omega)).2
      change 105 ∣ value xs at f
      omega

private theorem oddDivisor {a p : Nat} (hp : p%2 = 1) (d : a ∣ p) : a%2 = 1 := by
  obtain ⟨t,rfl⟩ := d
  rw [Nat.mul_mod] at hp
  by_cases e : a%2 = 0
  · simp [e] at hp
  · omega

/-- An odd number below 256² with no small odd divisor is coprime to
    every smaller positive odd number. -/
private theorem smallFactor {p : Nat} (hp : p%2 = 1) (bound : p < 65536)
    (cp : p.Coprime (df 255)) {u : Nat} (pu : u%2 = 1) (lt : u < p) :
    p.Coprime u := by
  let g := Nat.gcd p u
  have gp : g ∣ p := Nat.gcd_dvd_left _ _
  have gu : g ∣ u := Nat.gcd_dvd_right _ _
  have gl := Nat.le_of_dvd (by omega : 0 < u) gu
  have aux : ∀ a, a ∣ p → a ≤ 255 → a = 1 := by
    intro a d ha
    have ad := element (oddDivisor hp d) (by decide : 255%2 = 1) ha
    exact (Nat.Coprime.coprime_dvd_right ad cp).symm.eq_one_of_dvd d
  change g = 1
  by_cases h : g ≤ 255
  · exact aux _ gp h
  · obtain ⟨k,e⟩ := gp
    have ksmall : k ≤ 255 := by
      apply Nat.le_of_not_gt
      intro hk
      have := Nat.mul_le_mul (show 256 ≤ g by omega) (show 256 ≤ k by omega)
      omega
    have k1 := aux k ⟨g,by rw [e,Nat.mul_comm]⟩ ksmall
    rw [k1,Nat.mul_one] at e
    omega

def cop (q z : Nat) : Bool :=
  if z ≤ 255 then Nat.beq (Nat.gcd q (df z)) 1
  else Nat.ble (z+1) q && Nat.ble q 65535 && Nat.beq (q%2) 1 &&
    Nat.beq (Nat.gcd q (df 255)) 1

theorem copSound {q z : Nat} (pz : z%2 = 1) (ok : cop q z = true) :
    q.Coprime (df z) := by
  unfold cop at ok
  split at ok
  · exact Nat.eq_of_beq_eq_true ok
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  have pq := ok.1.2
  have bound : q < 65536 := by omega
  have cp : q.Coprime (df 255) := ok.2
  have h : z < q := by omega
  rename_i hz
  clear ok hz
  induction z using Nat.strongRecOn with
  | ind z ih =>
    match z with
    | 0 | 1 => exact Nat.coprime_one_right _
    | z+2 =>
      rw [df]
      exact Nat.Coprime.mul_right (smallFactor pq bound cp pz h)
        (ih z (by omega) (by omega) (by omega))

def ending (c d : Nat) := block (c-2*d) d

theorem endingDvd {c d e : Nat} (le : d ≤ e) (fit : 2*e ≤ c) :
    ending c d ∣ ending c e := by
  have h (i : Nat) (hi : i ≤ e) : df c = ending c i * df (c-2*i) := by
    unfold ending
    rw [← split, show c-2*i+2*i=c by omega]
  have eq := (h d le).symm.trans (h e (Nat.le_refl _))
  rw [show c-2*d = c-2*e+2*(e-d) by omega, split, ← Nat.mul_assoc] at eq
  exact ⟨_,(Nat.eq_of_mul_eq_mul_right (pos _) eq).symm⟩

/-- Each witness (h,z,q) excludes all lengths from the cursor through h. -/
abbrev Witness := Nat × Nat × Nat

def test (c l h z q : Nat) : Bool :=
  Nat.ble 2 q && Nat.beq (z%2) 1 && cop q z &&
  Nat.beq (ending c l % q) 0 &&
  (Nat.ble c (z+2*l) || (Nat.ble (2*h) c && !(Nat.beq (ending c h % df (z+2)) 0)))

theorem testSound {c b d l h z q : Nat} {xs : List Nat} (eqn : c = b+2*d)
    (rep : Represents b d xs) (lo : l ≤ d) (hi : d ≤ h) (ok : test c l h z q = true) :
    False := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨big,pz⟩,cp⟩,dvd⟩,rest⟩ := ok
  obtain ⟨_,_,_,_,ch,e⟩ := rep
  have w : ending c d = value xs := by
    unfold ending
    rw [show c-2*d=b by omega,e]
  have div : q ∣ value xs := by
    rw [← w]
    exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero dvd) (endingDvd lo (by omega))
  have ⟨lt,mul⟩ := forced ch pz (copSound pz cp) big div
  rcases rest with r | ⟨fit,miss⟩
  · omega
  · rw [← w] at mul
    have hn := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans mul (endingDvd hi fit))
    simp [hn] at miss

def ranges (c : Nat) : Nat → List Witness → Bool
  | l, [] => Nat.ble c (2*l+2)
  | l, (h,z,q)::ws => test c l h z q && ranges c (h+1) ws

theorem rangesSound {b d c : Nat} {xs : List Nat} (eqn : c = b+2*d)
    (rep : Represents b d xs) (l : Nat) (ws : List Witness) (lo : l ≤ d)
    (ok : ranges c l ws = true) : False := by
  induction ws generalizing l with
  | nil =>
    have := Nat.ble_eq.mp ok
    have := rep.1
    omega
  | cons w ws ih =>
    obtain ⟨h,z,q⟩ := w
    rw [ranges, Bool.and_eq_true] at ok
    by_cases hi : d ≤ h
    · exact testSound eqn rep lo hi ok.1
    · exact ih (h+1) (by omega) ok.2

def start (c : Nat) := if Nat.beq c 27 || Nat.beq c 245 then 3 else 2

def batch : Nat → List (List Witness) → Bool
  | _, [] => true
  | c, ws::rest => ranges c (start c) ws && batch (c+2) rest

def Covered (a n : Nat) : Prop :=
  ∀ b d xs, Represents b d xs → a ≤ b+2*d → b+2*d < a+2*n → b = 23 ∧ d = 2

theorem batchSound {a : Nat} {rows : List (List Witness)} (pa : a%2 = 1)
    (ok : batch a rows = true) : Covered a rows.length := by
  intro b d xs rep lo hi
  induction rows generalizing a with
  | nil => simp at hi; omega
  | cons ws rows ih =>
    simp only [List.length_cons] at hi
    rw [batch, Bool.and_eq_true] at ok
    have pb := rep.2.1
    have hd := rep.2.2.1
    by_cases eqn : a = b+2*d
    · by_cases h : start a ≤ d
      · exact False.elim (rangesSound eqn rep _ ws h ok.1)
      unfold start at h
      split at h
      next a1 =>
        simp only [Bool.or_eq_true,Nat.beq_eq] at a1
        rcases a1 with h27 | h245
        · omega
        · have hb : b = 241 := by omega
          have ed : d = 2 := by omega
          subst b d
          exact False.elim (reject245 rep)
      next => omega
    · exact ih (by omega) ok.2 (by omega) (by omega)

theorem join {a b n k : Nat} (h : Covered a n) (g : Covered b k)
    (e : a+2*n=b) : Covered a (n+k) := by
  intro u d xs rep lo hi
  by_cases t : u+2*d < b
  · exact h _ _ _ rep lo (by omega)
  · exact g _ _ _ rep (by omega) (by omega)

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.batchSound


