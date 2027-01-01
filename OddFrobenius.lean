import OddLucas

/-! The Frobenius congruence of the normalized Pell sequence in core Lean. -/
namespace DoubleFactorial.Odd.Lucas
open Units

private def bin : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => bin n k+bin n (k+1)

private theorem first (n : Nat) : bin n 0=1 := by cases n <;> rfl

private theorem past (n k : Nat) (l : n<k) : bin n k=0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [bin,ih _ (by omega),ih _ (by omega)]

private theorem last (n : Nat) : bin n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin,ih,past _ _ (by omega)]

private theorem mark (n k : Nat) :
    (k+1)*bin (n+1) (k+1)=(n+1)*bin n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [past 1 _ (by omega),past 0 _ (by omega),Nat.mul_zero,Nat.mul_zero]
  | succ n ih =>
    rw [bin,Nat.mul_add, ih k]
    cases k with
    | zero => rw [first,first]; grind
    | succ k =>
      have h := ih k
      rw [bin] at h ⊢
      grind

private def sum (n : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => sum n f k+bin n (k+1)*f (k+1)

private theorem shiftSum (n k : Nat) (f : Nat → Nat) :
    sum (n+1) f (k+1) = sum n (fun i => f i+f (i+1)) k + bin n (k+1)*f (k+1) := by
  induction k with
  | zero => simp only [sum,bin,first]; grind
  | succ k ih => rw [sum,ih,bin,sum]; grind

private theorem move (n k a b : Nat) (f g : Nat → Nat) :
    sum n (fun i => a*f i+b*g i) k=a*sum n f k+b*sum n g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum,ih,sum,sum]; grind

private theorem translates (F u n : Nat) :
    X F (u+1) 1 n=sum n (X F u 1) n ∧ Y F (u+1) 1 n=sum n (Y F u 1) n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have a : (fun i => X F u 1 i+X F u 1 (i+1)) =
        (fun i => (u+1)*X F u 1 i+F*Y F u 1 i) := by
      funext i; rw [stepX]; grind
    have b : (fun i => Y F u 1 i+Y F u 1 (i+1)) =
        (fun i => 1*X F u 1 i+(u+1)*Y F u 1 i) := by
      funext i; rw [stepY]; grind
    rw [shiftSum,shiftSum,past n (n+1) (by omega),a,b,move,move,stepX,stepY,ih.1,ih.2]
    simp

private theorem middle {q : Nat} (qr : PrimeDivisor q) (f : Nat → Nat) (i : Nat)
    (lt : i<q) : ∃ z, sum q f i=f 0+q*z := by
  induction i with
  | zero => exact ⟨0,by simp [sum]⟩
  | succ i ih =>
    obtain ⟨z,e⟩ := ih (by omega)
    have co := (qr.2 (i+1)).resolve_left (fun d => Nat.not_le_of_lt lt
      (Nat.le_of_dvd (by omega) d))
    have h : q ∣ (i+1)*bin q (i+1) := by
      have := mark (q-1) i
      rw [Nat.sub_add_cancel qr.1] at this
      rw [this]
      exact Nat.dvd_mul_right _ _
    obtain ⟨a,l⟩ := co.dvd_of_dvd_mul_left h
    refine ⟨z+a*f (i+1),?_⟩
    rw [sum,e,l]
    grind

theorem frobenius {q : Nat} (qr : PrimeDivisor q) (odd : q%2=1) (F u : Nat) :
    X F u 1 q % q = u%q := by
  induction u with
  | zero =>
    have z : ∀ i, i%2=1 → X F 0 1 i=0 := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro o
        match i with
        | 0 => omega
        | 1 => simp [X,power]
        | i+2 => rw [stepX,stepY,ih i (by omega) (by omega)]; simp
    rw [z q odd]
  | succ u ih =>
    obtain ⟨a,h⟩ := middle qr (X F u 1) (q-1) (by omega)
    have e := (translates F u q).1
    have k : sum q (X F u 1) q = 1+q*a+X F u 1 q := by
      conv => lhs; arg 3; rw [← Nat.sub_add_cancel qr.1]
      rw [sum,h,Nat.sub_add_cancel qr.1,last,Nat.one_mul]
      rfl
    rw [e,k,Nat.add_right_comm,Nat.add_mul_mod_self_left,Nat.add_comm 1,
      Nat.add_mod,ih,← Nat.add_mod]

theorem rankSize {F u q p : Nat} (g : UnitEq F u 1) (qr : PrimeDivisor q)
    (big : 1<q) (odd : q%2=1) (f : ¬q ∣ F) (op : p%2=1)
    (order : ∀ j, q ∣ Y F u 1 j ↔ p ∣ j) :
    (p ∣ q-1 ∨ p ∣ q+1) ∧ 2*p≤q+1 := by
  have id : X F u 1 q*X F u 1 q =
      u*u+F*(Y F u 1 (q-1)*Y F u 1 (q+1)) := by
    have prod : Y F u 1 (q-1)*Y F u 1 (q+1)+1=Y F u 1 q*Y F u 1 q := by
      have l : Y F u 1 (q-1)+X F u 1 q=u*Y F u 1 q := by
        have a := stepX F u 1 (q-1)
        have b := stepY F u 1 (q-1)
        rw [Nat.sub_add_cancel qr.1] at a b
        simp only [UnitEq,Nat.mul_one] at g
        rw [a,b, Nat.mul_add u _ (u*_ ), ← Nat.mul_assoc u u,g]
        grind
      rw [stepY F u 1 q]
      have s := norm g q
      simp only [UnitEq,Nat.mul_one] at g s
      have h := congrArg (fun z => z*(Y F u 1 q*Y F u 1 q)) g
      have j := congrArg (fun z => z*(u*Y F u 1 q+X F u 1 q)) l
      grind
    rw [norm g q,← prod]
    simp only [UnitEq,Nat.mul_one] at g
    rw [g]
    grind
  have m : (X F u 1 q*X F u 1 q)%q=(u*u)%q := by
    rw [Nat.mul_mod,frobenius qr odd,← Nat.mul_mod]
  rw [id] at m
  have t : q ∣ F*(Y F u 1 (q-1)*Y F u 1 (q+1)) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod_eq_sub] at m
    split at m <;> have := Nat.mod_lt (F*(Y F u 1 (q-1)*Y F u 1 (q+1))) qr.1 <;> omega

  have dv := ((qr.2 F).resolve_left f).dvd_of_dvd_mul_left t
  have choice : p ∣ q-1 ∨ p ∣ q+1 := by
    rcases qr.2 (Y F u 1 (q-1)) with h|co
    · exact Or.inl ((order _).mp h)
    exact Or.inr ((order _).mp (co.dvd_of_dvd_mul_left dv))
  refine ⟨choice,?_⟩
  have aux : ∀ j, p ∣ j → j%2=0 → 0<j → 2*p≤j := by
    rintro j ⟨n,h⟩ a b
    have h2 : 2≤n := by
      cases n with
      | zero => rw [Nat.mul_zero] at h; omega
      | succ n => by_cases z : n=0
                  · rw [z,Nat.mul_one] at h; omega
                  omega
    rw [h,Nat.mul_comm p]
    exact Nat.mul_le_mul_right _ h2
  rcases choice with h|h <;> have := aux _ h (by omega) (by omega) <;> omega

end DoubleFactorial.Odd.Lucas
