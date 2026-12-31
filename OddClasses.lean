import OddUniform

/-! Uniform bounds in terms of the square classes of the adjacent products. -/
namespace DoubleFactorial.Odd.Uniform
open Units Rank

/-- We do not require D to be squarefree. -/
def Classes (b d K : Nat) : Prop :=
  ∀ i, 1≤i → i<d → ∃ D y : Nat, 0<D ∧ D≤K ∧ 0<y ∧
    (b+2*i)*(b+2*i+2)=D*(y*y)

/-- Two distinct positive centres in the same Pell equation are separated
    by a factor of at least two. -/
theorem spacing {D u v x y : Nat} (hd : 0<D) (hv : 0<v) (hy : 0<y)
    (g : UnitEq D u v) (h : UnitEq D x y) (lt : u<x) : 2*u≤x := by
  have hu : 1<u := by
    have s := Nat.mul_pos hd (Nat.mul_pos hv hv)
    unfold UnitEq at g
    apply Nat.lt_of_not_ge
    intro low
    have := Nat.mul_le_mul low low
    omega
  have vy : v<y := by
    apply Nat.lt_of_not_ge
    intro le
    have z := Nat.mul_le_mul_left D (Nat.mul_le_mul le le)
    have r := Nat.mul_lt_mul_of_pos_left lt (by omega : 0<u)
    have t := Nat.mul_le_mul_right x (Nat.le_of_lt lt)
    unfold UnitEq at g h
    omega
  obtain ⟨a,b,_,e,f,j⟩ := down g h hu (Nat.le_of_lt vy) hy
  unfold UnitEq at e
  have pb : 0<b := by
    by_cases z : b=0
    · rw [z,Nat.zero_mul,Nat.mul_zero,Nat.zero_add] at e
      rw [z,Nat.mul_zero,Nat.add_zero,Nat.eq_one_of_mul_eq_one_right e,Nat.mul_one] at j
      omega
    omega
  have ha : 2≤a := by
    have := Nat.mul_pos hd (Nat.mul_pos pb pb)
    apply Nat.le_of_not_gt
    intro l
    have := Nat.mul_le_mul (show a≤1 by omega) (show a≤1 by omega)
    omega
  have := Nat.mul_le_mul_left u ha
  omega

private theorem pigeon (K : Nat) (f : Nat → Nat)
    (bound : ∀ i, i≤K → 0<f i ∧ f i≤K)
    (sep : ∀ i j, i<j → j≤K → f i≠f j) : False := by
  induction K generalizing f with
  | zero => have := bound 0 (Nat.le_refl _); omega
  | succ k ih =>
    let g (i : Nat) := if f i=k+1 then f (k+1) else f i
    apply ih g
    · intro i hi
      have := bound i (by omega)
      have := bound (k+1) (by omega)
      have := sep i (k+1) (by omega) (by omega)
      unfold g
      split <;> omega
    · intro i j ij l
      have := sep i j ij (by omega)
      have := sep i (k+1) (by omega) (by omega)
      have := sep j (k+1) (by omega) (by omega)
      unfold g
      split <;> split <;> omega

/-- More generally, the last floor(d/2) pairs require distinct square classes. -/
theorem length {b d K : Nat} (classes : Classes b d K) : d≤2*K+1 := by
  apply Nat.le_of_not_gt
  intro long
  let r := d-(K+1)
  have lr : 1≤r := by unfold r; omega
  have hr : r+K+1=d := by unfold r; omega
  let a (i : Nat) := b+2*(r+i)
  have pick : ∀ i : Nat, ∃ D : Nat, i≤K →
      0<D ∧ D≤K ∧ ∃ y : Nat, 0<y ∧ UnitEq D (a i+1) y := by
    intro i
    by_cases l : i≤K
    · obtain ⟨D,y,p,g,h,e⟩ := classes (r+i) (by omega) (by omega)
      refine ⟨D,fun _ => ⟨p,g,y,h,?_⟩⟩
      change a i*(a i+2)=_ at e
      unfold UnitEq
      grind
    exact ⟨0,fun j => False.elim (l j)⟩
  let f := fun i => (pick i).choose
  have ok : ∀ i, i≤K → 0<f i ∧ f i≤K ∧ ∃ y, 0<y ∧ UnitEq (f i) (a i+1) y :=
    fun i => (pick i).choose_spec
  apply pigeon K f (fun i le => ⟨(ok i le).1,(ok i le).2.1⟩)
  intro i j ij l e
  obtain ⟨p,_,v,pv,g⟩ := ok i (by omega)
  obtain ⟨_,_,y,py,h⟩ := ok j l
  rw [← e] at h
  have bad := spacing p pv py g h (by unfold a; omega)
  unfold a at bad
  omega

private theorem enlarge {w h j : Nat} (sc : SmallClass w h) (le : h≤j) : SmallClass w j := by
  obtain ⟨D,y,s,t,p,q,r,e,g,l⟩ := sc
  exact ⟨D,y,s,t,p,q,r,e,g,Nat.le_trans l (Nat.pow_le_pow_right (by decide) le)⟩

/-- A finite set of discriminants has a common height bound on the least
    solutions that exist. This proof does not compute a Pell table. -/
theorem commonHeight (K : Nat) :
    ∃ h, ∀ D x y, 0<D → D≤K → 0<y → UnitEq D x y → SmallClass (D*(y*y)) h := by
  induction K with
  | zero => exact ⟨0,by intros; omega⟩
  | succ K ih =>
    obtain ⟨h,old⟩ := ih
    by_cases sol : ∃ x y, 0<y ∧ UnitEq (K+1) x y
    · obtain ⟨s,t,p,g⟩ := sol
      refine ⟨h+s,?_⟩
      intro D x y hd le hy eq
      by_cases l : D≤K
      · exact enlarge (old D x y hd l hy eq) (by omega)
      have pow : s≤3^s := by
        suffices ∀ n : Nat, n+1≤3^n from Nat.le_trans (Nat.le_succ s) (this s)
        intro n
        induction n with
        | zero => decide
        | succ n ih => rw [Nat.pow_succ]; omega
      rw [show D=K+1 by omega]
      exact ⟨_,y,s,t,by omega,hy,p,rfl,g,Nat.le_trans pow
        (Nat.pow_le_pow_right (by decide) (by omega))⟩
    · refine ⟨h,?_⟩
      intro D x y hd le hy eq
      apply old D x y hd _ hy eq
      apply Nat.le_of_not_gt
      intro bad
      rw [show D=K+1 by omega] at eq
      exact sol ⟨x,y,hy,eq⟩

/-- Uniformity with respect to all odd primes and all lengths. No restriction
    on the primes in the square parts. -/
theorem boundedClasses (K : Nat) :
    ∃ B, ∀ b d xs, Represents b d xs → Classes b d K → block b d ≤ B := by
  obtain ⟨h,small⟩ := commonHeight K
  let L := 12*h+2*K+14
  refine ⟨(6*L+1)^(3*L),?_⟩
  intro b d xs rep classes
  obtain ⟨i,lo,hi,key⟩ := commonPair rep
  obtain ⟨D,y,hd,le,hy,e⟩ := classes i lo hi
  have eq : UnitEq D (b+2*i+1) y := by unfold UnitEq; grind
  have s := small D _ y hd le hy eq
  rw [← e] at s
  have u := (key h s).1
  have t := length classes
  have up : total 3 xs ≤ L := by unfold limit at u; unfold L; omega
  rw [rep.2.2.2.2.2]
  exact Nat.le_trans (Mass.ceiling rep.2.2.2.2.1)
    (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega)))

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.boundedClasses
