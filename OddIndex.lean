import OddEscape

/-! A height-free index obstruction for every represented block. -/
namespace DoubleFactorial.Odd.Uniform
open Units Rank

private theorem front (b d : Nat) : block b (d+1)=(b+2)*block (b+2) d := by
  apply Nat.eq_of_mul_eq_mul_right (pos b)
  rw [← split,Nat.mul_comm (b+2),Nat.mul_assoc,← show df (b+2)=(b+2)*df b from rfl,← split,
    show b+2*(d+1)=b+2+2*d by omega]

/-- Products at reflected positions are at least the product of the endpoints. -/
theorem reflected (b d : Nat) : ((b+2)*(b+2*d))^d ≤ (block b d)^2 := by
  induction d using Nat.strongRecOn generalizing b with
  | ind d ih =>
    match d with
    | 0 => exact Nat.le_refl _
    | 1 => simp [block,Nat.pow_two]
    | d+2 =>
      let E := (b+2)*(b+2*(d+2))
      have h : E+4*d=(b+2+2)*(b+2+2*d) := by unfold E; grind
      have mid := Nat.le_trans (Nat.pow_le_pow_left
        (Nat.le.intro h : E≤(b+2+2)*(b+2+2*d)) d) (ih d (by omega) (b+2))
      rw [block,front,← Nat.mul_assoc,Nat.mul_comm (b+2*(d+2)),Nat.mul_pow _ (block (b+2) d),
        Nat.pow_add,Nat.mul_comm (((b+2)*(b+2*(d+2)))^d)]
      exact Nat.mul_le_mul_left _ mid

private theorem residual {m L : Nat} {xs : List Nat} (ch : chain m xs)
    (bound : m≤3^L) : value xs ≤ (3^L)^(3*total 3 xs) := by
  induction xs generalizing m with
  | nil => simp [value,total]
  | cons u us ih =>
    obtain ⟨_,o,le,t⟩ := ch
    rw [total,Nat.mul_add,Nat.pow_add]
    have h := Nat.le_trans le bound
    have g := Mass.index o
    exact Nat.mul_le_mul (Nat.le_trans (Mass.single o) (Nat.le_trans
      (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega))))
      (ih t h)

private theorem powerBound {u n d T : Nat} (hu : 1<u) (hd : 2≤d)
    (hn : n≤9*T^2) (ine : 3^(T-(d-1)/2) ≤ 16*u^6*n^2) :
    3^T ≤ u^(34+2*d) := by
  by_cases lo : 24≤T
  · have upper := Nat.le_trans ine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
    rw [Nat.mul_pow 9,← Nat.pow_mul T] at upper
    have a := Nat.pow_le_pow_left upper 2
    rw [Nat.mul_pow (16*u^6),Nat.mul_pow 16,Nat.mul_pow (9^2),
      ← Nat.pow_mul u,← Nat.pow_mul T,← Nat.pow_mul 3] at a
    have cap := Nat.le_trans a (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Mass.poly T lo)))
    have b : 16^2*(9^2)^2 ≤ u^22 :=
      Nat.le_trans (by decide : 16^2*(9^2)^2 ≤ 2^22) (Nat.pow_le_pow_left hu 22)
    have z : 3^((T-(d-1)/2)*2) ≤ u^34*3^T := by
      apply Nat.le_trans cap
      rw [← Nat.mul_assoc,Nat.mul_right_comm (16^2),show 34=22+6*2 by decide,Nat.pow_add u]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)
    have c := Nat.mul_le_mul_right (3^d) z
    rw [← Nat.pow_add,Nat.mul_right_comm (u^34)] at c
    have inc : 3^d ≤ u^(2*d) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_left hu _)) _
    have e := Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ inc))
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=T) (by decide : 0<3))
    rw [← Nat.pow_add,Nat.pow_add u]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) e
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (show T≤23 by omega))
    (Nat.le_trans (by decide : 3^23≤2^38) (Nat.le_trans (Nat.pow_le_pow_left hu _)
      (Nat.pow_le_pow_right (by omega) (by omega))))

/-- The base and the square class may depend on the pair. -/
def Expansion (x u n : Nat) : Prop :=
  1<u ∧ ∃ D v : Nat, UnitEq D u v ∧ x=X D u v n

private theorem compareIndex {m b d x L u n : Nat} {xs : List Nat}
    (rep : Represents b d xs) (sub : chain m xs) (bound : m≤3^L)
    (lt : 1<x) (le : x≤b+2*d) (ev : 2 ∣ x)
    (dv : 3^(total 3 xs-(d-1)/2) ∣ x*x-1) (exp : Expansion x u n) :
    n*d≤6*L*(34+2*d) ∧ 3^(total 3 xs)≤u^(34+2*d) := by
  let T := total 3 xs
  obtain ⟨hu,D,v,g,e⟩ := exp
  have hd := rep.2.2.1
  have eq := rep.2.2.2.2.2
  have ce : b+2*d≤value xs := by
    rw [← eq]
    exact Nat.le_of_dvd (blockPos _ _) (Four.term ⟨d,by omega,Nat.le_refl _,rfl⟩)
  have s := Nat.le_trans le (Nat.le_trans ce (Mass.height sub))
  have p : 0<T := by
    by_cases z : total 3 xs=0
    · rw [z] at s; omega
    unfold T; omega
  have hn : 0<n := by
    by_cases z : n=0
    · rw [z] at e
      change x=1 at e; omega
    omega
  have low : u^n ≤ x := by rw [e]; exact growth n
  have size := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans (Nat.pow_le_pow_left hu n) (Nat.le_trans low s))
  rw [e,norm g n,Nat.add_sub_cancel] at dv
  rw [e] at ev
  have main := powerBound hu hd size (valuationBound g hu hn ev dv)
  have l := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans low le) d)
    (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (b+2*d) (by omega : 0<b+2)) d)
      (reflected b d))
  rw [eq,← Nat.pow_mul] at l
  have r := Nat.le_trans l (Nat.pow_le_pow_left (residual sub bound) 2)
  rw [← Nat.pow_mul,← Nat.pow_mul,show L*(3*total 3 xs*2)=T*(6*L) by unfold T; grind,Nat.pow_mul 3 T] at r
  have eq1 := Nat.pow_le_pow_left main (n*d)
  rw [Nat.pow_right_comm u] at eq1
  have final := Nat.le_trans eq1 (Nat.pow_le_pow_left r (34+2*d))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at final
  have t := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp final
  exact ⟨Nat.le_of_mul_le_mul_left t p,main⟩

/-- Every represented block has an adjacent pair whose centre cannot be
    a high Pell power in any square class. L can be any exponent with m ≤ 3^L. -/
theorem indexBound {b d m L : Nat} {xs : List Nat}
    (rep : Represents b d xs) (sub : chain m xs) (bound : m≤3^L) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ u n, Expansion (b+2*i+1) u n → n≤114*L := by
  obtain ⟨i,lo,hi,dv⟩ := adjacent rep
  have ob := rep.2.1
  refine ⟨i,lo,hi,?_⟩
  intro u n exp
  have eq : (b+2*i+1)*(b+2*i+1)=(b+2*i)*(b+2*i+2)+1 := by grind
  have t := compareIndex rep sub bound (by omega) (by omega) (by omega)
    (by rw [eq,Nat.add_sub_cancel]; exact dv) exp
  have hd := rep.2.2.1
  have z := Nat.mul_le_mul_left (6*L) (show 34+2*d≤19*d by omega)
  have k := Nat.le_trans t.1 z
  rw [← Nat.mul_assoc,show 6*L*19=114*L by omega] at k
  exact Nat.le_of_mul_le_mul_right k (by omega)

theorem pairIndex {b m L u n : Nat} {xs : List Nat}
    (rep : Represents b 2 xs) (sub : chain m xs) (bound : m≤3^L)
    (exp : Expansion (b+3) u n) : n≤114*L := by
  obtain ⟨i,lo,hi,f⟩ := indexBound rep sub bound
  rw [show i=1 by omega] at f
  exact f u n exp

/-- Both restrictions must be met by the same pair, independent of the
    number of distinct primes in its two members. -/
theorem sharedRestriction {b d m L : Nat} {xs : List Nat}
    (rep : Represents b d xs) (sub : chain m xs) (bound : m≤3^L) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ u n, Expansion (b+2*i+1) u n →
      n*d ≤ 6*L*(34+2*d) ∧
      ∀ p k, PrimeDivisor p → p%2=1 → 1<p → p^k ∣ block b d →
        3^(k*(p-1)) ≤ u^(6*(34+2*d)) := by
  obtain ⟨i,lo,hi,dv⟩ := adjacent rep
  have ob := rep.2.1
  have eqn := rep.2.2.2.2.2
  let a := b+2*i
  have e : (a+1)*(a+1)=a*(a+2)+1 := by grind
  have ev : 2 ∣ a+1 := by unfold a; omega
  refine ⟨i,lo,hi,?_⟩
  intro u n exp
  obtain ⟨idx,r⟩ := compareIndex rep sub bound (by unfold a; omega : 1<a+1)
    (by unfold a; omega) ev (by rw [e,Nat.add_sub_cancel]; exact dv) exp
  refine ⟨idx,?_⟩
  intro p k prime op hp dvd
  rw [eqn] at dvd
  have z := Mass.contribution sub prime op hp dvd
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) z)
  rw [Nat.mul_comm 6,Nat.pow_mul,Nat.mul_comm 6,Nat.pow_mul u]
  exact Nat.pow_le_pow_left r _

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.sharedRestriction
#print axioms DoubleFactorial.Odd.Uniform.indexBound
