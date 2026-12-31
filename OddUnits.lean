import OddThirteen

/-! Positive Pell units and divisibility at a variable prime. -/
namespace DoubleFactorial.Odd.Units

/-- Coordinates of (u + v sqrt(D))^n, including n = 0. -/
def power (D u v : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 =>
    let z := power D u v n
    (u*z.1+D*v*z.2, v*z.1+u*z.2)

abbrev X (D u v n : Nat) := (power D u v n).1
abbrev Y (D u v n : Nat) := (power D u v n).2

theorem stepX (D u v n : Nat) :
    X D u v (n+1) = u*X D u v n+D*v*Y D u v n := by rfl
theorem stepY (D u v n : Nat) :
    Y D u v (n+1) = v*X D u v n+u*Y D u v n := by rfl

theorem add (D u v n m : Nat) :
    X D u v (n+m)=X D u v n*X D u v m+D*Y D u v n*Y D u v m ∧
    Y D u v (n+m)=Y D u v n*X D u v m+X D u v n*Y D u v m := by
  induction m with
  | zero => simp [X,Y,power]
  | succ m ih =>
    rw [Nat.add_succ,stepX,stepY,ih.1,ih.2,stepX,stepY]
    constructor <;> grind

theorem compose (D u v m n : Nat) :
    X D u v (m*n)=X D (X D u v m) (Y D u v m) n ∧
    Y D u v (m*n)=Y D (X D u v m) (Y D u v m) n := by
  induction n with
  | zero => simp [X,Y,power]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm, (add D u v m _).1,(add D u v m _).2,ih.1,ih.2]
    exact ⟨(stepX ..).symm,(stepY ..).symm⟩

def UnitEq (D u v : Nat) := u*u=D*(v*v)+1

theorem norm {D u v : Nat} (h : UnitEq D u v) (n : Nat) :
    UnitEq D (X D u v n) (Y D u v n) := by
  unfold UnitEq at *
  induction n with
  | zero => simp [X,Y,power]
  | succ n ih =>
    rw [stepX,stepY]
    have a := congrArg (fun x => x*(X D u v n*X D u v n)) h
    have b := congrArg (fun x => x*(D*(Y D u v n*Y D u v n))) h
    grind

theorem growth {D u v : Nat} (n : Nat) : u^n ≤ X D u v n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [stepX,Nat.pow_succ,Nat.mul_comm _ u]
    exact Nat.le_trans (Nat.mul_le_mul_left u ih) (Nat.le_add_right _ _)

/-- First-order expansion with an integral remainder. -/
theorem linear (D u v n : Nat) :
    (∃ r, X D u v n = u^n+D*(v*v)*r) ∧
    (∃ s, Y D u v n = v*(n*u^(n-1)+D*(v*v)*s)) := by
  induction n with
  | zero => exact ⟨⟨0,by simp [X,power]⟩,⟨0,by simp [Y,power]⟩⟩
  | succ n ih =>
    obtain ⟨⟨r,e⟩,⟨s,f⟩⟩ := ih
    rw [stepX,stepY,e,f,Nat.pow_succ, Nat.add_sub_cancel]
    refine ⟨⟨u*r+(n*u^(n-1)+D*(v*v)*s),?_⟩,⟨r+u*s,?_⟩⟩
    · grind
    · cases n with
      | zero => simp; grind
      | succ n =>
        rw [Nat.add_sub_cancel,Nat.pow_succ]
        grind

private theorem coprimeAdd {q a b : Nat} (h : q.Coprime a) (d : q ∣ b) :
    q.Coprime (a+b) := by
  obtain ⟨k,rfl⟩ := d
  unfold Nat.Coprime at *
  rw [Nat.mul_comm q k,Nat.gcd_add_mul_right_right,h]



private theorem trim {q x r k : Nat} (h : q.Coprime r) :
    q^k ∣ x*r ↔ q^k ∣ x :=
  ⟨(h.pow_left k).dvd_of_dvd_mul_right,fun t => Nat.dvd_mul_right_of_dvd t _⟩

private theorem mulStep {D u v q : Nat} (co : q.Coprime u) (sq : q*q ∣ D*(v*v)) :
    q.Coprime (X D u v q) ∧ ∃ r, Y D u v q=q*v*r ∧ q.Coprime r := by
  obtain ⟨z,w⟩ := sq
  obtain ⟨⟨i,e⟩,⟨j,f⟩⟩ := linear D u v q
  rw [e,f,w]
  refine ⟨coprimeAdd (co.pow_right _) ⟨q*z*i,by ac_rfl⟩,
    u^(q-1)+q*z*j,?_,coprimeAdd (co.pow_right _) ⟨z*j,by ac_rfl⟩⟩
  grind

/-- At any prime q with q² dividing Dv², the second coordinate of
    the nth power has exactly the q-order of n*v. -/
theorem lift {D u v q : Nat} (prime : PrimeDivisor q) (big : 1<q)
    (co : q.Coprime u) (sq : q*q ∣ D*(v*v)) (n k : Nat) :
    q^k ∣ Y D u v n ↔ q^k ∣ n*v := by
  induction n using Nat.strongRecOn generalizing u v with
  | ind n ih =>
    by_cases z : n=0
    · subst n; simp [Y,power]
    rcases prime.2 n with ⟨m,h⟩ | cn
    · have lt : m<n := by
        have p : 0<m := by
          by_cases t : m=0
          · rw [t,Nat.mul_zero] at h; contradiction
          omega
        have t := Nat.mul_lt_mul_of_pos_right big p
        rw [Nat.one_mul] at t
        omega
      obtain ⟨cx,r,f,cr⟩ := mulStep co sq
      have g : q*q ∣ D*(Y D u v q*Y D u v q) := by
        have d : q ∣ Y D u v q := ⟨v*r,by rw [f,Nat.mul_assoc]⟩
        exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul d d) _
      rw [h,(compose D u v q m).2,ih m lt cx g,f,
        show m*(q*v*r) = q*m*v*r by ac_rfl,trim cr]
    · obtain ⟨r,e⟩ := (linear D u v n).2
      have dq : q ∣ D*(v*v) := Nat.dvd_trans (Nat.dvd_mul_right _ _) sq
      have cp := coprimeAdd (cn.mul_right (co.pow_right (n-1))) (Nat.dvd_mul_right_of_dvd dq r)
      rw [e,trim cp,Nat.mul_comm n,trim cn]

/-- For a prime dividing Dv² once, take one qth power before lifting.
    This retains the possible extra valuation of the first step. -/
theorem liftOnce {D u v q : Nat} (prime : PrimeDivisor q) (big : 1<q)
    (co : q.Coprime u) (dq : q ∣ D*(v*v)) (n k : Nat)
    (h : q^k ∣ Y D u v n) : q^k ∣ n*Y D u v q := by
  obtain ⟨⟨i,e⟩,⟨j,f⟩⟩ := linear D u v q
  have cx : q.Coprime (X D u v q) := by
    rw [e]
    exact coprimeAdd (co.pow_right _) (Nat.dvd_mul_right_of_dvd dq _)
  have dy : q ∣ Y D u v q := by
    rw [f]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_add (Nat.dvd_mul_right _ _)
      (Nat.dvd_mul_right_of_dvd dq _)) _
  have sq : q*q ∣ D*(Y D u v q*Y D u v q) :=
    Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul dy dy) _
  apply (lift prime big cx sq n k).mp
  rw [← (compose D u v q n).2,Nat.mul_comm q,(compose D u v n q).2,
    ((linear D (X D u v n) (Y D u v n) q).2.choose_spec)]
  exact Nat.dvd_mul_right_of_dvd h _

#print axioms liftOnce

end DoubleFactorial.Odd.Units
