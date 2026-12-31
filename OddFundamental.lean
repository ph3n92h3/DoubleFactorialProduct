import OddContinuant
import OddCompanion

/-! Height restrictions with a variable Pell discriminant. -/
namespace DoubleFactorial.Odd.Uniform
open Units Rank

/-- Unlike Expansion, this specifies the class and uses its least positive unit. -/
def FundamentalAt (D x : Nat) : Prop :=
  ∃ y, 0<y ∧ UnitEq D x y ∧ ∀ i j, UnitEq D i j → 0<j → y≤j

theorem fundamentalIff {D x : Nat} : FundamentalAt D x ↔
    ∃ u v, 0<v ∧ UnitEq D u v ∧ (∀ i j, UnitEq D i j → 0<j → v≤j) ∧ x=X D u v 1 := by
  simp only [X,power,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  constructor
  · rintro ⟨v,p,h,m⟩
    exact ⟨x,v,p,h,m,rfl⟩
  · rintro ⟨u,v,p,h,m,rfl⟩
    exact ⟨v,p,h,m⟩

theorem classMod {D x y : Nat} (e : 2 ∣ x) (g : UnitEq D x y) : D%4=3 := by
  have a := Cycle.squareMod x
  have b := Cycle.squareMod y
  unfold UnitEq at g
  rw [g,Nat.add_mod,Nat.mul_mod D,b] at a
  rcases (show y%2=0 ∨ y%2=1 by omega) with h|h <;> rw [h] at a <;> omega

theorem fundamentalHeight {D x : Nat} (e : 2 ∣ x) (one : FundamentalAt D x) :
    x≤3^(2*D) := by
  obtain ⟨y,_,g,minY⟩ := one
  obtain ⟨s,t,pt,h,hs⟩ := Cycle.smallUnit (classMod e g)
  have z := minY s t h pt
  have a := Nat.mul_le_mul_left D (Nat.mul_le_mul z z)
  apply Nat.le_trans _ hs
  apply Nat.le_of_not_gt
  intro lt
  have := Nat.mul_lt_mul_of_pos_right lt (show 0<x by omega)
  have := Nat.mul_le_mul_left s (Nat.le_of_lt lt)
  unfold UnitEq at g h
  omega

theorem fundamentalWindow {D a : Nat} (odd : a%2=1) (one : FundamentalAt D (a+1)) :
    a*(a+2)<3^(4*D) := by
  have h := fundamentalHeight (by omega) one
  have k := Nat.mul_le_mul h h
  rw [← Nat.pow_add,show 2*D+2*D=4*D by omega] at k
  have eq : (a+1)*(a+1)=a*(a+2)+1 := by grind
  omega

theorem pairHeight {D b : Nat} {xs : List Nat} (rep : Represents b 2 xs)
    (one : FundamentalAt D (b+3)) : value xs<3^(4*D) := by
  have ob := rep.2.1
  have h := fundamentalHeight (by omega) one
  have k := Nat.mul_le_mul h h
  rw [← Nat.pow_add,show 2*D+2*D=4*D by omega,pairSquare rep] at k
  exact k

theorem tailLower {a m k : Nat} (h : 3^a+2*k≤m+2) :
    3^(a*k)≤df m := by
  by_cases az : a=0
  · simpa [az] using (show 1≤df m from pos m)
  have p := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤a by omega)
  rw [Nat.pow_one] at p
  induction k generalizing m with
  | zero => simpa using (show 1≤df m from pos m)
  | succ k ih =>
    match m with
    | 0 | 1 => omega
    | m+2 =>
      rw [df,Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (3^a)]
      exact Nat.mul_le_mul (by omega) (ih (by omega))

/-- Count the top k factors of the largest residual double factorial. Neither
    the size of D nor the number of residual factors is fixed. -/
theorem noFirstPower {D b m a k : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (top : 3^a+2*k≤m+2) (le : 4*D≤a*k) :
    ¬FundamentalAt D (b+3) := by
  intro one
  have h := pairHeight rep one
  have t : df m≤value (m::xs) := Nat.le_mul_of_pos_right _ (positive xs)
  exact Nat.not_le_of_lt h (Nat.le_trans (Nat.pow_le_pow_right (by decide) le)
    (Nat.le_trans (tailLower top) t))

/-- For every slope A the case D ≤ A m is impossible once m ≥ 2·3^(16A).
    The threshold is a symbolic consequence of a product inequality. -/
theorem superlinear {D b m A : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (one : FundamentalAt D (b+3)) (big : 2*3^(16*A)≤m) : A*m<D := by
  apply Nat.lt_of_not_ge
  intro bad
  apply noFirstPower (a:=16*A) (k:=(m+3)/4) rep _ _ one
  · omega
  · have h := Nat.mul_le_mul_left A (show m≤4*((m+3)/4) by omega)
    grind

/-- The same adjacent pair works simultaneously for every representative D
    of its square class and for every prime power in the entire block. -/
theorem variableClass {b d : Nat} {xs : List Nat} (rep : Represents b d xs) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ D y : Nat, (b+2*i)*(b+2*i+2)=D*(y*y) →
      total 3 xs ≤ 24*D+2*((d-1)/2)+14 ∧
      ∀ p k, PrimeDivisor p → p%2=1 → 1<p → p^k ∣ block b d →
        k*(p-1) ≤ 6*(24*D+2*((d-1)/2)+14) := by
  obtain ⟨i,lo,hi,key⟩ := commonPair rep
  refine ⟨i,lo,hi,?_⟩
  intro D y eq
  have ob := rep.2.1
  have unit : UnitEq D (b+2*i+1) y := by unfold UnitEq; grind
  have md := classMod (by omega) unit
  have py : 0<y := by
    apply Nat.pos_of_ne_zero
    intro z
    have := Nat.mul_pos (show 0<b+2*i by omega) (show 0<b+2*i+2 by omega)
    rw [z,Nat.zero_mul,Nat.mul_zero] at eq
    omega
  obtain ⟨s,t,pt,g,h⟩ := Cycle.smallUnit md
  have r := key (2*D) ⟨D,y,s,t,by omega,py,pt,eq,g,h⟩
  rw [show limit (2*D) d=24*D+2*((d-1)/2)+14 by unfold limit; omega] at r
  exact r

theorem effectiveBound {K b d : Nat} {xs : List Nat} (rep : Represents b d xs)
    (cl : Classes b d K) :
    let H := 26*K+14
    total 3 xs≤H ∧ block b d≤(6*H+1)^(3*H) := by
  obtain ⟨i,lo,hi,key⟩ := variableClass rep
  obtain ⟨D,y,_,le,_,eq⟩ := cl i lo hi
  have t := length cl
  have := (key D y eq).1
  refine ⟨by omega,?_⟩
  rw [rep.2.2.2.2.2]
  exact Nat.le_trans (Mass.ceiling rep.2.2.2.2.1)
    (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem effectiveEscape {L b d : Nat} {xs : List Nat} (rep : Represents b d xs)
    (large : 26*df (2*L+1)+14<total 3 xs) :
    ∃ i, 1≤i ∧ i<d ∧ OddOrderAbove ((b+2*i)*(b+2*i+2)) L := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt large
  refine (effectiveBound rep (K:=df (2*L+1)) ?_).1
  intro i lo hi
  apply kernelBound
  · have ob := rep.2.1
    rw [Nat.mul_mod,show (b+2*i)%2=1 by omega,show (b+2*i+2)%2=1 by omega]
  exact fun h => no ⟨i,lo,hi,h⟩

theorem primeCap {q b : Nat} {xs : List Nat} (pr : PrimeDivisor q)
    (big : 1<q) (odd : q%2=1) (ch : chain b xs) (dv : q ∣ value xs) : q≤b := by
  apply Nat.le_of_not_gt
  intro l
  have h : total q xs=0 := by
    clear dv
    induction xs generalizing b with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨_,_,le,t⟩ := ch
      rw [total,Rank.zero (by omega : a<q),ih t (by omega)]
  have z := ((valueExact pr odd big ch).iff big).mp (show q^1 ∣ value xs by rwa [Nat.pow_one])
  omega

/-- Every prime factor of the class leaves a large cofactor. -/
theorem cofactor {D b m A p : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (one : FundamentalAt D (b+3)) (big : 2*3^(16*A)≤m)
    (pr : PrimeDivisor p) (hp : 1<p) (op : p%2=1) (dv : p ∣ D) : A<D/p := by
  have l := superlinear rep one big
  obtain ⟨y,_,g,_⟩ := one
  unfold UnitEq at g
  rw [pairSquare rep] at g
  have h := Nat.add_right_cancel g
  have ch := rep.2.2.2.2.1
  obtain ⟨u,v,_,t⟩ := ch
  have le := primeCap pr hp op (show chain m (m::xs) from ⟨u,v,Nat.le_refl _,t⟩)
    (by rw [h]; exact Nat.dvd_mul_right_of_dvd dv _)
  apply Nat.lt_of_not_ge
  intro bad
  have z := Nat.mul_le_mul le bad
  rw [Nat.mul_div_cancel' dv,Nat.mul_comm m] at z
  omega

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.noFirstPower
#print axioms DoubleFactorial.Odd.Uniform.variableClass
#print axioms DoubleFactorial.Odd.Uniform.effectiveEscape
#print axioms DoubleFactorial.Odd.Uniform.cofactor
