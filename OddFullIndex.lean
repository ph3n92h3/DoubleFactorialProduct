import OddMixed

/-! Full-index primitive divisors at a common position, uniformly for
    every Pell expansion of the chosen centre. -/
namespace DoubleFactorial.Odd.Lucas
open Units Rank Uniform

def Pass (n a d : Nat) (ys : List Nat) : Prop :=
  let l := Test n a d ys
  let r := Test n (a+2) d ys
  (l ∨ r) ∧ (n≠3 ∨ df 13 ∣ a*(a+2) → l ∧ r)

private theorem mixed {b d i n u a p : Nat} {ys : List Nat}
    (rep : Represents b d ys) (lo : 1≤i) (hi : i<d)
    (h : Expansion (b+2*i+1) u n) (pr : PrimeDivisor p) (hp : 5≤p)
    (op : p%2=1) (en : n=3^(a+1)*p) : Pass n (b+2*i) d ys := by
  obtain ⟨hu,D,v,g,ex⟩ := h
  have ob := rep.2.1
  have od := oddIndex (n:=n) g (by rw [← ex]; omega)
  have on' : n%2=1 := by omega
  let A := D*(v*v)
  have gu : UnitEq A u 1 := by simpa [UnitEq,A] using g
  have eq : X A u 1 n=b+2*i+1 := by rw [ex]; exact (normalize D u v n).1.symm
  have ej : n=(3^a*p)*3 := by rw [en,Nat.pow_succ,Nat.mul_right_comm]
  have hk : 3≤3^(a+1) := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤a+1 by omega)
  have hj : 3≤3^a*p := Nat.le_trans (by omega : 3≤p) (Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide)))
  have only : ∀ r, PrimeDivisor r → 1<r → r ∣ n → r=3 ∨ r=p := by
    intro r qr hr dv
    rw [en] at dv
    rcases qr.2 3 with t | co
    · exact .inl (primeEqual Orders.three hr t)
    exact .inr (primeEqual pr hr ((co.pow_right _).dvd_of_dvd_mul_left dv))
  have sq : X A u 1 n * X A u 1 n = (b+2*i)*(b+2*i+2)+1 := by rw [eq]; grind
  have pos := Nat.mul_pos (by omega : 0<b+2*i) (by omega : 0<b+2*i+2)
  have l := mixedWitness gu hu pr hp op on' en ej hk hj only (Or.inl eq) sq pos
    (by omega) (Nat.dvd_mul_right _ _)
  have eq' : X A u 1 n + 1 = b+2*i+2 := by omega
  have r := mixedWitness gu hu pr hp op on' en ej hk hj only (Or.inr eq') sq pos
    (by omega) (Nat.dvd_mul_left _ _)
  have left := propagate rep (show Four.InBlock b d (b+2*i) from ⟨i,lo,by omega,rfl⟩)
    (Or.inl (rfl : b+2*i+2=b+2*i+2)) on' gu l
  rw [Nat.mul_comm (b+2*i)] at r
  have right := propagate rep (show Four.InBlock b d (b+2*i+2) from
    ⟨i+1,by omega,by omega,by omega⟩) (Or.inr (rfl : b+2*i+2=b+2*i+2)) on' gu r
  exact ⟨.inl left,fun _ => ⟨left,right⟩⟩

theorem fullAt {b d i n u : Nat} {ys : List Nat}
    (rep : Represents b d ys) (lo : 1≤i) (hi : i<d)
    (h : Expansion (b+2*i+1) u n) (large : 1<n) (shape : Shape n) :
    Pass n (b+2*i) d ys := by
  obtain ⟨a,p,en,sh⟩ := shape
  rcases sh with rfl | ⟨pr,hp,_,op⟩
  · rw [Nat.mul_one] at en
    cases a with
    | zero => rw [en] at large; omega
    | succ k =>
      subst n
      obtain ⟨one,both⟩ := blockPower rep lo hi h Orders.three (by decide)
        (Nat.dvd_refl (3^(k+1)))
      refine ⟨one,?_⟩
      rintro (ne | dd)
      · apply both
        by_cases t : k=0
        · rw [t] at ne; exact False.elim (ne (by decide))
        exact .inr (.inl (by omega))
      exact both (.inr (.inr dd))
  cases a with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at en
    subst n
    obtain ⟨one,both⟩ := blockTest rep lo hi h pr large (Nat.dvd_refl p)
    exact ⟨one,fun _ => both hp⟩
  | succ j => exact mixed rep lo hi h pr hp op en

theorem fullPair (height : PairBound) {b m n u : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (dv : df 13 ∣ value (m::xs))
    (ex : Expansion (b+3) u n) (big : 1<n) :
    Test n (b+2) 2 (m::xs) ∧ Test n (b+4) 2 (m::xs) := by
  have prod : (b+2)*(b+4)=value (m::xs) := by have := pairSquare rep; grind
  exact (fullAt (i:=1) rep (by decide) (by decide) ex big (indexShape height rep ex)).2
    (.inr (by rw [show b+2*1+2=b+4 by omega,show b+2*1=b+2 by omega,prod]; exact dv))

theorem fullBlock (height : PairBound) {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ u n, Expansion (b+2*i+1) u n →
      Shape n ∧ (1<n → Pass n (b+2*i) d (m::xs)) := by
  obtain ⟨i,l,h,a⟩ := adjacent rep
  refine ⟨i,l,h,fun u n ex => ?_⟩
  have sk := shapeAt height rep l h a ex
  exact ⟨sk,fun big => fullAt rep l h ex big sk⟩

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.fullAt
#print axioms DoubleFactorial.Odd.Lucas.fullPair
#print axioms DoubleFactorial.Odd.Lucas.fullBlock
