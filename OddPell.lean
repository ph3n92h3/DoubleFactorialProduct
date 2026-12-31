import OddPair

/-! Descent for a square class of the two-term product, without a smoothness bound. -/
namespace DoubleFactorial.Odd

namespace Pell

private def Inv (x y : Nat) : Prop :=
  (2 ∣ x → 17 ∣ x) ∧ (2 ∣ y → 17 ∣ y) ∧
  (3 ∣ y → 23 ∣ y) ∧ (3 ∣ x+y → 23 ∣ x+34*y) ∧
  (3 ∣ x+2*y → 23 ∣ x+12*y)

private theorem step {x y : Nat} (h : Inv x y) :
    Inv (34*x+1155*y) (x+34*y) := by
  obtain ⟨a,b,c,d,e⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t; specialize b (by omega); omega
  · intro t; specialize a (by omega); omega
  · intro t; exact d (by omega)
  · intro t; specialize e (by omega); omega
  · intro t; specialize c (by omega); omega

private theorem descend {x y : Nat} (h : x*x=1155*(y*y)+1) (hy : 0<y) :
    ∃ a b, b<y ∧ a*a=1155*(b*b)+1 ∧ x=34*a+1155*b ∧ y=a+34*b := by
  have lo : 1155*y < 34*x := by
    apply Nat.lt_of_not_ge
    intro le
    have t := Nat.mul_le_mul le le
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 1155 y 1155 y,h] at t
    omega
  have hi : x ≤ 34*y := by
    apply Nat.le_of_not_gt
    intro gt
    have t := Nat.mul_lt_mul_of_pos_left gt (show 0<34*y by omega)
    have u := Nat.mul_le_mul_right x (Nat.le_of_lt gt)
    rw [Nat.mul_mul_mul_comm] at t
    have := Nat.mul_pos hy hy
    omega
  let a := 34*x-1155*y
  let b := 34*y-x
  have fx : x=34*a+1155*b := by unfold a b; omega
  have fy : y=a+34*b := by unfold a b; omega
  refine ⟨a,b,by omega,?_,fx,fy⟩
  rw [fx,fy] at h
  grind

theorem obstruction {x y : Nat} (h : x*x=1155*(y*y)+1) :
    (2 ∣ x → 17 ∣ x) ∧ (3 ∣ y → 23 ∣ y) := by
  suffices Inv x y from ⟨this.1,this.2.2.1⟩
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases z : y=0
    · subst y
      simp at h
      have : x=1 := Nat.eq_one_of_mul_eq_one_right h
      subst x
      unfold Inv
      decide
    obtain ⟨a,b,lt,g,u,v⟩ := descend h (by omega)
    rw [u,v]
    exact step (ih b lt g)

end Pell

theorem pairSquare {b : Nat} {xs : List Nat} (rep : Represents b 2 xs) :
    (b+3)*(b+3)=value xs+1 := by
  rw [← rep.2.2.2.2.2]
  change (b+3)*(b+3)=(b+4)*((b+2)*1)+1
  simp only [Nat.mul_one,Nat.add_mul,Nat.mul_add,Nat.mul_comm]
  omega

private theorem nine {t : Nat} (d9 : 9 ∣ 1155*(t*t)) : 3 ∣ t := by
  rcases Orders.three.2 t with d|co
  · exact d
  change 3*3 ∣ 3*385*(t*t) at d9
  rw [Nat.mul_assoc] at d9
  have sub := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) d9
  exact False.elim ((by decide : 3≠1)
    (((by decide : Nat.Coprime 3 385).mul_right (co.mul_right co)).eq_one_of_dvd sub))

private theorem close {n : Nat} (u : 17 ∣ n) (v : 17 ∣ n+1) : False := by
  have h := Nat.dvd_sub v u
  rw [Nat.add_sub_cancel_left] at h
  exact (by decide : ¬17 ∣ 1) h

theorem noSquare1155 {b t : Nat} {xs : List Nat} (rep : Represents b 2 xs)
    (dv : df 11 ∣ value xs) (form : value xs=1155*(t*t)) : False := by
  have eqn := pairSquare rep
  rw [form] at eqn
  have h := Pell.obstruction eqn
  have ob := rep.2.1
  have h17 := h.1 (by clear h; omega)
  have d9 := Nat.dvd_trans (by decide +kernel : 9 ∣ df 11) dv
  rw [form] at d9
  have d3 := nine d9
  have d23 : 23 ∣ value xs := by
    rw [form]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (h.2 d3) _) _
  have inc := (forced rep.2.2.2.2.1 (by decide : 15%2=1)
    (by decide +kernel : Nat.Coprime 23 (df 15)) (by decide) d23).2
  have a := Nat.dvd_trans (element (by decide : 17%2=1) (by decide) (Nat.le_refl _)) inc
  have u := Nat.dvd_mul_right_of_dvd h17 (b+3)
  rw [pairSquare rep] at u
  exact close a u

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.noSquare1155
