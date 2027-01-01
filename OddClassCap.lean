import OddIndexCap

/-! A bound for the moving square class with an absolute coefficient for
    pairs. The chosen position works for every representation by a square. -/
namespace DoubleFactorial.Odd.Lucas
open Rank Units Uniform Cycle

theorem shapeCap {n : Nat} (h : Shape n) (cap : n<81) : n≤69 := by
  obtain ⟨a,r,e,hr⟩ := h
  have pr : 0<r := by rcases hr with h|h; omega; have := h.2.1; omega
  by_cases small : a≤1
  · have b := Nat.pow_le_pow_right (by decide : 0<3) small
    have t : r≤23 := by rcases hr with h|⟨_,_,_,_⟩ <;> omega
    exact Nat.le_trans (Nat.le_of_eq e) (Nat.mul_le_mul b t)
  by_cases mid : a=2
  · rw [mid] at e
    have o : r%2=1 := by rcases hr with h|⟨_,_,_,_⟩ <;> omega
    omega
  have high := Nat.pow_le_pow_right (by decide : 0<3) (show 3≤a by omega)
  have ub := Nat.le_mul_of_pos_right (3^a) pr
  have lt : a<4 := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.pow_le_pow_right (by decide : 0<3) bad
    omega
  rw [show a=3 by omega] at e
  omega

/-- At a single position, uniformly over *all* bases including the least one. -/
theorem boundedBlock (height : PairBound) {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ u n, Expansion (b+2*i+1) u n →
      n≤69 ∧ Shape n ∧ (1<n → Pass n (b+2*i) d (m::xs)) := by
  obtain ⟨i,l,h,a⟩ := adjacent rep
  refine ⟨i,l,h,fun u n ex => ?_⟩
  have sk := shapeAt height rep l h a ex
  exact ⟨shapeCap sk (indexCap height rep l h a ex),sk,fun big => fullAt rep l h ex big sk⟩

private theorem chooseIndex {a D y : Nat} (pa : 0<a) (eq : a*(a+2)=D*(y*y)) :
    ∃ E u n, E≤D ∧ Free E ∧ Indexed E (a+1) n ∧ Expansion (a+1) u n := by
  obtain ⟨E,z,ed,pe,pz,e,f⟩ := peeler (Nat.mul_pos pa (by omega)) eq
  have h : UnitEq E (a+1) z := by unfold UnitEq; grind
  obtain ⟨u,v,hu,pv,g,_,_,mi⟩ := leastUnit pe h pz
  obtain ⟨n,k,_⟩ := generate g h hu mi
  exact ⟨E,u,n,ed,f,⟨u,v,hu,pv,g,mi,k⟩,hu,E,v,g,k⟩

/-- The threshold B is chosen after the coefficient D. For B=1 this
    forces full-index witnesses on both sides of any small class. -/
theorem pairThreshold (height : PairBound) {b m D y B : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (eq : value (m::xs)=D*(y*y))
    (low : (36*B)*(36*B)*D≤m*m) :
    ∃ n, B<n ∧ n≤69 ∧ Shape n ∧
      (1≤B → df 13 ∣ value (m::xs) →
        Test n (b+2) 2 (m::xs) ∧ Test n (b+4) 2 (m::xs)) := by
  have h : (b+2)*(b+2+2)=D*(y*y) := by have := pairSquare rep; grind
  obtain ⟨E,u,n,ed,f,idx,ex⟩ := chooseIndex (by omega) h
  obtain ⟨i,l,r,bound⟩ := boundedBlock height rep
  rw [show i=1 by omega] at bound
  obtain ⟨cap,sh,_⟩ := bound u n ex
  have big : B<n := by
    apply Nat.lt_of_not_ge
    intro small
    have t := Nat.mul_le_mul_left 36 small
    exact Nat.not_le_of_lt (indexedPair rep idx f)
      (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul t t) ed) low)
  exact ⟨n,big,cap,sh,fun _ dv => fullPair height rep dv ex (by omega)⟩

theorem squarePair (height : PairBound) {b m D y : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (eq : value (m::xs)=D*(y*y)) :
    m*m < 2484*2484*D := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨n,lo,hi,_⟩ := pairThreshold (B:=69) height rep eq bad
  omega

theorem squareBlock (height : PairBound) {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ D y, (b+2*i)*(b+2*i+2)=D*(y*y) →
      m*m < (1242*d+4)*(1242*d+4)*D := by
  obtain ⟨i,l,r,bound⟩ := boundedBlock height rep
  refine ⟨i,l,r,fun D y eq => ?_⟩
  obtain ⟨E,u,n,ed,f,idx,ex⟩ := chooseIndex (by omega) eq
  have t := Nat.mul_le_mul_left d (bound u n ex).1
  have h : 18*(d*n)+4≤1242*d+4 := by omega
  exact Nat.lt_of_lt_of_le (indexedWindow rep idx f)
    (Nat.mul_le_mul (Nat.mul_le_mul h h) ed)

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.boundedBlock
#print axioms DoubleFactorial.Odd.Lucas.pairThreshold
#print axioms DoubleFactorial.Odd.Lucas.squarePair
#print axioms DoubleFactorial.Odd.Lucas.squareBlock
