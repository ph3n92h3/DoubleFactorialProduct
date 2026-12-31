import OddClasses

/-! Large representations require large primes to odd order. -/
namespace DoubleFactorial.Odd.Uniform
open Rank

private theorem squarePart (n : Nat) (hn : 0<n) :
    ∃ D y : Nat, 0<D ∧ 0<y ∧ n=D*(y*y) ∧ ∀ a : Nat, 1<a → ¬ a*a ∣ D := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases has : ∃ a : Nat, 1<a ∧ a*a ∣ n
    · obtain ⟨a,ha,m,e⟩ := has
      have hm : 0<m := by
        by_cases z : m=0
        · rw [z,Nat.mul_zero] at e; omega
        omega
      have lt : m<n := by
        have z := Nat.mul_lt_mul_of_pos_right
          (show 1<a*a from Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (by omega))) hm
        rw [Nat.one_mul] at z
        omega
      obtain ⟨D,y,p,q,f,free⟩ := ih m lt hm
      exact ⟨D,a*y,p,Nat.mul_pos (by omega) q,by rw [e,f]; ac_rfl,free⟩
    exact ⟨n,1,hn,by decide,by simp,fun a h d => has ⟨a,h,d⟩⟩

private theorem exactAt {q : Nat} (hp : PrimeDivisor q) (big : 1<q) (n : Nat) (hn : 0<n) :
    ∃ e, Exact q e n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases hp.2 n with ⟨m,h⟩|co
    · have pm : 0<m := by
        by_cases z : m=0
        · rw [z,Nat.mul_zero] at h; omega
        omega
      have l := Nat.mul_lt_mul_of_pos_right big pm
      rw [Nat.one_mul] at l
      obtain ⟨e,r,f,c⟩ := ih m (by omega) pm
      exact ⟨e+1,r,by rw [h,f,Nat.pow_succ',Nat.mul_assoc],c⟩
    exact ⟨0,n,by simp,co⟩

/-- Only odd multiplicities are restricted. Arbitrary square factors are allowed. -/
def OddOrderAbove (w L : Nat) : Prop :=
  ∃ p e : Nat, L<p ∧ 1<p ∧ p%2=1 ∧ PrimeDivisor p ∧ Exact p (2*e+1) w

theorem kernelBound {w L : Nat} (ow : w%2=1) (h : ¬OddOrderAbove w L) :
    ∃ D y : Nat, 0<D ∧ D≤df (2*L+1) ∧ 0<y ∧ w=D*(y*y) := by
  obtain ⟨D,y,p,q,g,free⟩ := squarePart w (by omega)
  have od : D%2=1 := by
    rw [g,Nat.mul_mod] at ow
    by_cases z : D%2=0
    · simp [z] at ow
    omega
  refine ⟨D,y,p,Nat.le_of_dvd (pos _) (dividesOfOrders od ?_),q,g⟩
  intro r big prime odd
  rcases prime.2 D with ⟨k,e⟩|co
  · have cop := (prime.2 k).resolve_left fun u =>
      free r big (by rw [e]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) u)
    have exactD : Exact r 1 D := ⟨k,by rw [Nat.pow_one,e],cop⟩
    have le : r≤L := by
      apply Nat.le_of_not_gt
      intro high
      obtain ⟨i,a⟩ := exactAt prime big y q
      apply h
      refine ⟨r,i,high,big,odd,prime,?_⟩
      rw [g,← Nat.pow_two,Nat.add_comm (2*i)]
      exact exactD.mul (a.pow 2)
    exact ⟨1,exactD,by rw [Nat.pow_one]; exact element odd (by omega) (by omega)⟩
  exact ⟨0,⟨D,by simp,co⟩,by simp⟩

/-- In any unbounded family, some adjacent product has an unbounded
    odd-order prime. There is no restriction on the length or on multiplicity. -/
theorem largeOddOrder (L : Nat) :
    ∃ B, ∀ b d xs, Represents b d xs → B < block b d →
      ∃ i, 1≤i ∧ i<d ∧ OddOrderAbove ((b+2*i)*(b+2*i+2)) L := by
  obtain ⟨B,bound⟩ := boundedClasses (df (2*L+1))
  refine ⟨B,?_⟩
  intro b d xs rep big
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt big
  apply bound b d xs rep
  intro i lo hi
  apply kernelBound
  · have ob := rep.2.1
    rw [Nat.mul_mod,show (b+2*i)%2=1 by omega,show (b+2*i+2)%2=1 by omega]
  exact fun h => no ⟨i,lo,hi,h⟩

theorem largePair (L : Nat) :
    ∃ B, ∀ b xs, Represents b 2 xs → B < value xs → OddOrderAbove (value xs) L := by
  obtain ⟨B,f⟩ := largeOddOrder L
  refine ⟨B,?_⟩
  intro b xs rep big
  obtain ⟨i,lo,hi,h⟩ := f b 2 xs rep (by rw [rep.2.2.2.2.2]; exact big)
  rw [show i=1 by omega,Nat.mul_comm] at h
  rw [← rep.2.2.2.2.2]
  change OddOrderAbove ((b+4)*((b+2)*1)) L
  rw [Nat.mul_one]
  exact h

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.largeOddOrder
#print axioms DoubleFactorial.Odd.Uniform.largePair
