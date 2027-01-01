import OddMoving

/-! Simultaneous bounds on the squarefree part and the fundamental index. -/
namespace DoubleFactorial.Odd.Uniform
open Units

def Indexed (D x n : Nat) : Prop :=
  ∃ u v, 1<u ∧ 0<v ∧ UnitEq D u v ∧
    (∀ i j, UnitEq D i j → 0<j → v≤j) ∧ x=X D u v n

theorem selfClass {x w : Nat} (e : x*x=w+1) : FundamentalAt w x := by
  exact ⟨1,by decide,by simpa [UnitEq] using e,fun _ _ _ p => p⟩

theorem powerUpper {D u v : Nat} (g : UnitEq D u v) (n : Nat) :
    X D u v n≤(2*u)^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    let a := X D u v n
    let z := Y D u v n
    have normA : a*a=D*(z*z)+1 := norm g n
    have sq : (D*v*z)*(D*v*z)≤(u*a)*(u*a) := by
      rw [Nat.mul_mul_mul_comm u a u a,normA,show u*u=D*(v*v)+1 from g]
      have t : (D*v*z)*(D*v*z)=D*(v*v)*(D*(z*z)) := by ac_rfl
      rw [t]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have le : D*v*z≤u*a := by
      apply Nat.le_of_not_gt
      intro lt
      have := Nat.mul_le_mul lt lt
      rw [Nat.succ_mul,Nat.mul_succ] at this
      omega
    rw [stepX,Nat.pow_succ']
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ ih)
    change u*a+D*v*z≤2*u*a
    rw [Nat.mul_assoc 2 u a]
    omega

theorem jointHeight {D x n : Nat} (ev : 2 ∣ x) (h : Indexed D x n) :
    x≤3^(2*(D*n)) := by
  obtain ⟨u,v,_,_,g,least,eq⟩ := h
  have md := classMod (x:=X D u v n) (by rw [← eq]; exact ev) (norm g n)
  obtain ⟨s,t,pt,f,cap⟩ := Cycle.shortUnit md
  have us : u≤s := by
    have l := least s t f pt
    have a := Nat.mul_le_mul_left D (Nat.mul_le_mul l l)
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.mul_lt_mul_of_pos_right lt (show 0<u by omega)
    have := Nat.mul_le_mul_left s (Nat.le_of_lt lt)
    unfold UnitEq at g f
    omega
  rw [eq,← Nat.mul_assoc,Nat.pow_mul]
  exact Nat.le_trans (powerUpper g n) (Nat.pow_le_pow_left (by omega) n)

theorem jointAll {b d m D A i n : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (lo : 1≤i) (hi : i<d) (h : Indexed D (b+2*i+1) n)
    (big : 2*3^(16*(A+1)*A)≤m) : A*m<d*(D*n) := by
  have ob := rep.2.1
  have height := jointHeight (by omega) h
  apply blockSlope rep lo hi height _ big
  by_cases z : D*n=0
  · rw [z] at height; simp at height; omega
  omega

theorem jointPair {b m D n : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (h : Indexed D (b+3) n) :
    value (m::xs)<3^(4*(D*n)) ∧
    ∀ a k, 3^a+2*k≤m+2 → a*k<4*(D*n) := by
  have ob := rep.2.1
  have height := jointHeight (by omega) h
  have w := Nat.mul_le_mul height height
  rw [pairSquare rep,← Nat.pow_add,show 2*(D*n)+2*(D*n)=4*(D*n) by omega] at w
  refine ⟨w,?_⟩
  intro a k fit
  have l : df m≤value (m::xs) := Nat.le_mul_of_pos_right _ (positive xs)
  apply Nat.lt_of_not_ge
  intro bad
  exact Nat.not_le_of_lt (show value (m::xs)<_ from w)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) bad) (Nat.le_trans (tailLower fit) l))

/-- One squarefree coefficient and one odd index witness both the upper and
    lower restrictions. The parameters in the lower bounds are chosen last. -/
theorem jointWitness {b d m L : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (bound : m≤3^L) :
    ∃ i D y n, 1≤i ∧ i<d ∧ 0<D ∧ 0<y ∧ (∀ a, 1<a → ¬a*a ∣ D) ∧
      (b+2*i)*(b+2*i+2)=D*(y*y) ∧ Indexed D (b+2*i+1) n ∧
      n%2=1 ∧ n≤114*L ∧
      (∀ A, 2*3^(16*(A+1)*A)≤m → A*m<d*(D*n)) ∧
      (d=2 → value (m::xs)<3^(4*(D*n)) ∧
        ∀ a k, 3^a+2*k≤m+2 → a*k<4*(D*n)) := by
  obtain ⟨u,v,_,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨u,v,Nat.le_refl _,t⟩
  obtain ⟨i,lo,hi,r⟩ := indexBound rep ch bound
  have ob := rep.2.1
  obtain ⟨D,y,hd,hy,e,free⟩ := squarePart ((b+2*i)*(b+2*i+2)) (Nat.mul_pos (by omega) (by omega))
  have normX : UnitEq D (b+2*i+1) y := by unfold UnitEq; grind
  obtain ⟨s,t,hs,ht,g,_,_,minS⟩ := leastUnit hd normX hy
  obtain ⟨n,eq,_⟩ := generate g normX hs minS
  have h : Indexed D (b+2*i+1) n := ⟨s,t,hs,ht,g,minS,eq⟩
  have odd := oddIndex (n:=n) g (by rw [← eq]; omega)
  refine ⟨i,D,y,n,lo,hi,hd,hy,free,e,h,by omega,r s n ⟨hs,D,t,g,eq⟩,
    fun _ big => jointAll rep lo hi h big,?_⟩
  intro two
  subst d
  rw [show i=1 by omega] at h
  exact jointPair rep h

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.jointWitness
#print axioms DoubleFactorial.Odd.Uniform.jointPair
#print axioms DoubleFactorial.Odd.Uniform.selfClass
