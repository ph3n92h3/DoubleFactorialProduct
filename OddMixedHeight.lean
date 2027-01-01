import OddThreePart

/-! Growth and valuation estimates for two different prime divisors of an
    odd index. The factor at the cubic predecessor is taken on one side. -/
namespace DoubleFactorial.Odd.Lucas
open Units Rank Uniform

def Prev (A x j : Nat) := A*(Y A x 1 j*Y A x 1 j)

theorem prevEq {A x : Nat} (g : UnitEq A x 1) (j : Nat) : UnitEq (Prev A x j) (X A x 1 j) 1 := by
  simpa [UnitEq,Prev] using norm g j

theorem iterateX (A x j l : Nat) :
    X A x 1 (j*l)=X (Prev A x j) (X A x 1 j) 1 l := by
  rw [(compose ..).1,(normalize ..).1]
  rfl

theorem iterateY (A x j l : Nat) :
    Y A x 1 (j*l)=Y A x 1 j * Y (Prev A x j) (X A x 1 j) 1 l := by
  rw [(compose ..).2,(normalize ..).2]
  rfl

private theorem cubeX {A x : Nat} (_g : UnitEq A x 1) : X A x 1 3=x*(x*x+3*A) := by
  simp [X,power]; grind

private theorem ge26 {A x : Nat} (g : UnitEq A x 1) (hx : 1<x) {j : Nat} (l : 3≤j) :
    26≤X A x 1 j := by
  by_cases le : j=3
  · rw [le,cubeX g]
    have lo := Nat.mul_le_mul hx hx
    simp only [UnitEq,Nat.mul_one] at g
    exact Nat.le_trans (by decide : 26≤2*13) (Nat.mul_le_mul hx (by omega))
  by_cases e : j=4
  · rw [e,stepX A x 1 3,cubeX g]
    have lo := Nat.mul_le_mul hx hx
    simp only [UnitEq,Nat.mul_one] at g
    have z := Nat.mul_le_mul hx (Nat.mul_le_mul hx (by omega : 13≤x*x+3*A))
    omega
  apply Nat.le_trans _ (growth j)
  exact Nat.le_trans (by decide : 26≤2^5)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 5≤j)) (Nat.pow_le_pow_left hx j))

/-- The cubic predecessor contributes at most a cube root on either side. -/
theorem cubicGcd {B s z : Nat} (h : UnitEq B s 1) (big : 3≤s)
    (side : X B s 1 3=z+1 ∨ X B s 1 3+1=z) : Nat.gcd z B ^ 3 ≤ z := by
  have e := h
  simp only [UnitEq,Nat.mul_one] at e
  have ext : X B s 1 3=s+B*(4*s) := by rw [cubeX h,e]; grind
  have small : Nat.gcd z B ≤ s+1 := by
    have l := Nat.gcd_dvd_left z B
    have r := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right z B) (4*s)
    rw [ext] at side
    rcases side with left|right
    · have eq : s-1+B*(4*s)=z := by omega
      have t : Nat.gcd z B ∣ s-1+B*(4*s) := by rw [eq]; exact l
      exact Nat.le_trans (Nat.le_of_dvd (by omega : 0<s-1) ((Nat.dvd_add_left r).mp t)) (by omega)
    have eq : s+1+B*(4*s)=z := by omega
    have t : Nat.gcd z B ∣ s+1+B*(4*s) := by rw [eq]; exact l
    exact Nat.le_of_dvd (by omega) ((Nat.dvd_add_left r).mp t)
  apply Nat.le_trans (Nat.pow_le_pow_left small _)
  have up : (s+1)^3 + 1 ≤ X B s 1 3 := by
    obtain ⟨i,rfl⟩ : ∃ i, s=i+3 := ⟨s-3,by omega⟩
    have eq : X B (i+3) 1 3=(i+3+1)^3+1+(3*i^3+24*i^2+57*i+34) := by
      rw [cubeX h]
      have := congrArg (fun z => (i+3)*z) e
      grind
    omega
  omega

private theorem sixth {F p : Nat} (hu : 675≤F) (hp : 5≤p) : p^6<F^(p-3) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases l : 5≤p
    · have a := Nat.pow_le_pow_left (show p+1≤2*p by omega) 6
      rw [Nat.mul_pow] at a
      rw [show p+1-3=(p-3)+1 by omega,Nat.pow_succ F]
      apply Nat.lt_of_le_of_lt a
      rw [Nat.mul_comm (2^6)]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (ih l) (by decide : 0<2^6))
        (Nat.mul_le_mul_left _ (by omega))
    rw [show p=4 by omega]
    exact Nat.lt_of_lt_of_le (by decide : 5^6 < 675^2) (Nat.pow_le_pow_left hu 2)

/-- This also provides room for the entire possible p-adic overlap. -/
theorem oldPrimeBudget {A x k p z : Nat} (g : UnitEq A x 1) (hx : 1<x) (hk : 3≤k)
    (hp : 5≤p) (lo : X A x 1 (k*p)≤z+1) : (Prev A x k*p^2)^3<z^2 := by
  let F := Prev A x k
  let s := X A x 1 k
  have gs := prevEq g k
  have big : 26≤s := ge26 g hx hk
  have he : s*s=F+1 := by simpa [UnitEq,F,s] using gs
  have hf : 675≤F := by have := Nat.mul_le_mul big big; omega
  have base : s^p≤z := by
    rw [iterateX] at lo
    have add : 0<Y F s 1 (p-1) := by
      rw [show p-1=p-2+1 by omega,stepY,Nat.one_mul]
      have := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0<s))
        (growth (D:=F) (v:=1) (p-2))
      omega
    have h := Nat.mul_le_mul_left s (growth (D:=F) (u:=s) (v:=1) (p-1))
    have z' : 0<F*Y F s 1 (p-1) := Nat.mul_pos (by omega) add
    change X F s 1 p ≤ z+1 at lo
    rw [show p=p-1+1 by omega,stepX,Nat.mul_one] at lo
    rw [show p=p-1+1 by omega,Nat.pow_succ']
    omega
  have h : (F*p^2)^3 < F^p := by
    rw [Nat.mul_pow,← Nat.pow_mul,show 2*3=6 by decide]
    have r := Nat.mul_lt_mul_of_pos_left (sixth hf hp) (Nat.pow_pos (n:=3) (by omega : 0<F))
    rwa [← Nat.pow_add,Nat.add_sub_of_le (by omega : 3≤p)] at r
  apply Nat.lt_of_lt_of_le h
  have l := Nat.pow_le_pow_left (by omega : F≤s*s) p
  rw [Nat.mul_pow] at l
  rw [Nat.pow_two]
  exact Nat.le_trans l (Nat.mul_le_mul base base)

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.oldPrimeBudget
#print axioms DoubleFactorial.Odd.Lucas.cubicGcd
