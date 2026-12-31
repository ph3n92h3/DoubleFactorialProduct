import OddUnits

/-! A comparison with an arbitrary positive Pell solution in the same square class. -/
namespace DoubleFactorial.Odd.Units

theorem down {D u v x y : Nat} (g : UnitEq D u v) (h : UnitEq D x y)
    (hu : 1<u) (le : v≤y) (hy : 0<y) :
    ∃ a b, b<y ∧ UnitEq D a b ∧ x=u*a+D*v*b ∧ y=v*a+u*b := by
  unfold UnitEq at g h
  have px : 0<x := by
    by_cases z : x=0
    · rw [z,Nat.zero_mul] at h; omega
    omega
  have lo : D*v*y < u*x := by
    have eq : (u*x)*(u*x)=(D*v*y)*(D*v*y)+D*(v*v)+D*(y*y)+1 := by
      rw [Nat.mul_mul_mul_comm,g,h]
      grind
    apply Nat.lt_of_not_ge
    intro t
    have := Nat.mul_le_mul t t
    omega
  have hi : v*x ≤ u*y := by
    have eq : (u*y)*(u*y)+v*v = (v*x)*(v*x)+y*y := by
      rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm v x v x,g,h]
      grind
    apply Nat.le_of_not_gt
    intro t
    have p := Nat.mul_pos (by omega : 0<u) hy
    have s := Nat.mul_lt_mul_of_pos_left t p
    have r := Nat.mul_le_mul_right (v*x) (Nat.le_of_lt t)
    have := Nat.mul_le_mul le le
    omega
  let a := u*x-D*v*y
  let b := u*y-v*x
  have da : a+D*v*y=u*x := Nat.sub_add_cancel (Nat.le_of_lt lo)
  have db : b+v*x=u*y := Nat.sub_add_cancel hi
  have fx : x=u*a+D*v*b := by
    have r := congrArg (fun z => z*x) g
    grind
  have fy : y=v*a+u*b := by
    have r := congrArg (fun z => z*y) g
    grind
  have lt : b<y := by
    have := Nat.mul_le_mul_right b hu
    rw [Nat.succ_mul,Nat.one_mul] at this
    omega
  refine ⟨a,b,lt,?_,fx,fy⟩
  unfold UnitEq
  have t := congrArg (fun z => z*(a*a)) g
  have s := congrArg (fun z => z*(D*(b*b))) g
  rw [fx,fy] at h
  grind

theorem generate {D u v x y : Nat} (g : UnitEq D u v) (h : UnitEq D x y)
    (hu : 1<u) (least : ∀ i j, UnitEq D i j → 0<j → v≤j) :
    ∃ n, x=X D u v n ∧ y=Y D u v n := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases z : y=0
    · subst y
      unfold UnitEq at h
      simp at h
      exact ⟨0,Nat.eq_one_of_mul_eq_one_right h,rfl⟩
    have hy : 0<y := by omega
    obtain ⟨a,b,t,p,e,f⟩ := down g h hu (least x y h hy) hy
    obtain ⟨n,rfl,rfl⟩ := ih b t p
    exact ⟨n+1,e,f⟩

theorem leastUnit {D s t : Nat} (hD : 0<D) (h : UnitEq D s t) (ht : 0<t) :
    ∃ u v, 1<u ∧ 0<v ∧ UnitEq D u v ∧ v≤t ∧ u≤s ∧
      ∀ i j, UnitEq D i j → 0<j → v≤j := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    by_cases m : ∀ i j, UnitEq D i j → 0<j → t≤j
    · refine ⟨s,t,?_,ht,h,Nat.le_refl _,Nat.le_refl _,m⟩
      have := Nat.mul_pos hD (Nat.mul_pos ht ht)
      unfold UnitEq at h
      apply Nat.lt_of_not_ge
      intro e
      have := Nat.mul_le_mul e e
      omega
    have small : ∃ i j, UnitEq D i j ∧ 0<j ∧ j<t := by
      apply Classical.byContradiction
      intro no
      exact m fun i j e p => Nat.le_of_not_gt fun q => no ⟨i,j,e,p,q⟩
    obtain ⟨i,j,e,p,q⟩ := small
    obtain ⟨u,v,a,b,g,le,li,l⟩ := ih j q e p
    refine ⟨u,v,a,b,g,by omega,Nat.le_trans li ?_,l⟩
    have z := Nat.mul_le_mul_left D (Nat.mul_le_mul (Nat.le_of_lt q) (Nat.le_of_lt q))
    unfold UnitEq at e h
    apply Nat.le_of_not_gt
    intro bad
    have k := Nat.mul_lt_mul_of_pos_left bad (show 0<i by omega)
    have := Nat.mul_le_mul_right s (Nat.le_of_lt bad)
    omega

/-- A prime of the discriminant part Dv² can be compared at every index. -/
theorem liftNorm {D u v q k n : Nat} (g : UnitEq D u v)
    (prime : PrimeDivisor q) (big : 1<q) (dv : q ∣ D*(v*v))
    (h : q^k ∣ D*(Y D u v n*Y D u v n)) :
    q^k ∣ D*(n*Y D u v q*(n*Y D u v q)) := by
  have co : q.Coprime u := by
    rcases prime.2 u with d|c
    · have r := Nat.dvd_mul_right_of_dvd d u
      rw [g] at r
      have := Nat.dvd_one.mp ((Nat.dvd_add_right dv).mp r)
      omega
    exact c
  have pass : ∀ a, a ∣ q^k → a ∣ Y D u v n → a ∣ n*Y D u v q := by
    intro a e f
    obtain ⟨i,rfl⟩ := divisorOfPower prime e
    exact liftOnce prime big co dv n i f
  obtain ⟨r,s,dr,ds,eq⟩ := Nat.dvd_mul.mp h
  obtain ⟨a,b,da,db,ab⟩ := Nat.dvd_mul.mp ds
  rw [← ab] at eq
  have ee := eq.symm
  have da' := pass a (by rw [ee]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _) da
  have db' := pass b (by rw [ee]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _) db
  rw [ee]
  exact Nat.mul_dvd_mul dr (Nat.mul_dvd_mul da' db')

private theorem alternating (D u v n : Nat) : u ∣ X D u v n ∨ u ∣ Y D u v n := by
  induction n with
  | zero => exact Or.inr (Nat.dvd_zero _)
  | succ n ih =>
    rw [stepX,stepY]
    rcases ih with h|h
    · exact Or.inr (Nat.dvd_add (Nat.dvd_mul_left_of_dvd h _) (Nat.dvd_mul_right _ _))
    · exact Or.inl (Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left_of_dvd h _))

private theorem oddFactor {x y : Nat} (h : ¬2 ∣ x*y) : ¬2 ∣ x :=
  fun e => h (Nat.dvd_mul_right_of_dvd e _)

theorem centerDiv {D u v n : Nat} (g : UnitEq D u v) (e : 2 ∣ X D u v n) :
    u ∣ X D u v n := by
  have odd : ¬2 ∣ D*(Y D u v n*Y D u v n) := by
    have r := Nat.dvd_mul_right_of_dvd e (X D u v n)
    rw [norm g n] at r
    omega
  have oy : ¬2 ∣ Y D u v n := fun h =>
    odd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _)
  have od := oddFactor odd
  have ov : ¬2 ∣ v := by
    obtain ⟨s,f⟩ := (linear D u v n).2
    rw [f] at oy
    exact oddFactor oy
  have eu : 2 ∣ u := by
    have h : (u*u)%2=0 := by
      rw [g,Nat.add_mod,Nat.mul_mod,Nat.mul_mod v v,show D%2=1 by omega,show v%2=1 by omega]
    by_cases p : 2 ∣ u
    · exact p
    rw [Nat.mul_mod,show u%2=1 by omega] at h
    contradiction
  exact (alternating D u v n).resolve_right fun d => oy (Nat.dvd_trans eu d)

private theorem threeNorm {D u v n : Nat} (g : UnitEq D u v) (e : 2 ∣ X D u v n)
    (d : 3 ∣ D*(Y D u v n*Y D u v n)) : 3 ∣ D*(v*v) := by
  have h : ¬3 ∣ u := by
    intro t
    have m := Nat.dvd_trans t (centerDiv g e)
    have r := Nat.dvd_mul_right_of_dvd m (X D u v n)
    rw [norm g n] at r
    omega
  have sq : (u*u)%3=1 := by
    rw [Nat.mul_mod]
    rcases (show u%3=1 ∨ u%3=2 by omega) with p|p <;> rw [p] <;> rfl
  rw [g] at sq
  omega

private theorem cube {D u v : Nat} (h : UnitEq D u v) :
    X D u v 3 ≤ 4*u^3 := by
  have e : X D u v 3 + 3*u=4*u^3 := by
    simp only [X,power,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
    unfold UnitEq at h
    have := congrArg (fun z => z*u) h
    grind
  omega

theorem valuationBound {D u v n k : Nat} (g : UnitEq D u v)
    (hu : 1<u) (hn : 0<n) (e : 2 ∣ X D u v n)
    (h : 3^k ∣ D*(Y D u v n*Y D u v n)) : 3^k ≤ 16*u^6*n^2 := by
  by_cases z : k=0
  · rw [z,Nat.pow_zero]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (Nat.pow_pos hn)
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1≤k)) h
  have r := liftNorm g Orders.three (by decide) (threeNorm g e d) h
  rw [Nat.mul_mul_mul_comm,← Nat.mul_assoc,Nat.mul_right_comm] at r
  have pos3 : 0 < D*(Y D u v 3*Y D u v 3) := by
    have high := Nat.le_trans (Nat.pow_le_pow_left (show 2≤u by omega) 3)
      (growth (D:=D) (v:=v) 3)
    have lim := Nat.mul_le_mul high high
    rw [norm g 3] at lim
    omega
  have up := Nat.le_of_dvd (Nat.mul_pos pos3 (Nat.mul_pos hn hn)) r
  have t := Nat.mul_le_mul (cube g) (cube g)
  rw [norm g 3,Nat.mul_mul_mul_comm,← Nat.pow_add] at t
  rw [Nat.pow_two n]
  exact Nat.le_trans up (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_succ _) t))

end DoubleFactorial.Odd.Units
#print axioms DoubleFactorial.Odd.Units.liftNorm
