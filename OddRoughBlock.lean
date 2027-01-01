import OddPacking

/-! A bound for every divisor of the index made up of primes above P.
    In a longer block at least one adjacent pair works simultaneously for
    all expansions and all such divisors (with P fixed). -/
namespace DoubleFactorial.Odd.Lucas
open Uniform

private theorem chainHead {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs)) :
    chain m (m::xs) := by
  obtain ⟨l,o,_,t⟩ := rep.2.2.2.2.1
  exact ⟨l,o,Nat.le_refl _,t⟩

theorem roughPair {b m P r u n : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (ex : Expansion (b+3) u n) (d : r ∣ n) (big : 1<r)
    (rough : Rough P r) (l : 1<P) (o : P%2=1) :
    df P^(r*2)<m^(3*P) := by
  have ob := rep.2.1
  have odd := block_parity b 1
  rw [rep.2.2.2.2.2,ob] at odd
  obtain ⟨F,pf,k,h⟩ := descend ex (by omega) odd (pairSquare rep) big d rough.avoids
  apply costOfKeep l o (by omega) (chainHead rep) pf k
  rw [Nat.pow_mul]
  exact Nat.pow_lt_pow_left h (by decide)

private def Heavy (P R x : Nat) :=
  ∃ u n r, Expansion x u n ∧ r ∣ n ∧ R≤r ∧ Rough P r

private theorem localDrop {P R a : Nat} (o : a%2=1) (b : 1<R) (h : Heavy P R (a+1)) :
    ∃ F, 0<F ∧ Keeps (fun q => q≤P) (a*(a+2)) F ∧ F^R<a*(a+2) := by
  obtain ⟨u,n,r,ex,d,l,s⟩ := h
  have ow : a*(a+2)%2=1 := by rw [Nat.mul_mod,o,show (a+2)%2=1 by omega]
  obtain ⟨F,pf,k,t⟩ := descend ex (by omega) ow (by grind) (by omega : 1<r) d s.avoids
  exact ⟨F,pf,k,Nat.lt_of_le_of_lt (Nat.pow_le_pow_right pf l) t⟩

private theorem along {P R b d : Nat} (o : b%2=1) (big : 1<R) (l : 2≤d)
    (all : ∀ i, 1≤i → i<d → Heavy P R (b+2*i+1)) :
    ∃ F, 0<F ∧ Keeps (fun q => q≤P) (block b d) F ∧ F^R*(b+2*d)<block b d^2 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases low : d=1
    · subst d
      have eq : block b 2=(b+2)*(b+4) := by
        simp only [block,Nat.mul_one]; exact Nat.mul_comm ..
      obtain ⟨F,pf,k,h⟩ := localDrop (a:=b+2) (by omega) big (all 1 (by omega) (by omega))
      rw [eq]
      refine ⟨F,pf,k,?_⟩
      rw [Nat.pow_two]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by omega : 0<b+4))
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    let c := b+2*d
    let w := block b d
    obtain ⟨A,pa,ka,ha⟩ := ih (by omega) (fun i li hi => all i li (by omega))
    obtain ⟨B,pb,kb,hb⟩ := localDrop (a:=c) (by unfold c; omega) big (all d (by omega) (by omega))
    have pw : 0<w := by
      have := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
      change 0<w^2 at this
      exact Nat.pos_of_ne_zero (by intro z; rw [z] at this; contradiction)
    have pc : 0<c := by unfold c; omega
    have pp : 0<c+2 := by omega
    rw [block, show b+2*(d+1)=c+2 by unfold c; omega]
    refine ⟨A*B,Nat.mul_pos pa pb,?_,?_⟩
    · have k := Keeps.mul pw (Nat.mul_pos pc pp) ka kb
      intro q pr g oq lp e dv
      apply k q pr g oq lp e
      rw [Nat.mul_left_comm, Nat.mul_comm w]
      exact Nat.dvd_mul_left_of_dvd dv _
    change A^R*c<w^2 at ha
    have h := Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (Nat.mul_pos pc pp)
    rw [Nat.mul_pow,Nat.mul_pow]
    suffices c*((A^R*B^R)*(c+2))<c*((c+2)^2*w^2) from Nat.lt_of_mul_lt_mul_left this
    rw [show c*((A^R*B^R)*(c+2))=A^R*c*B^R*(c+2) by ac_rfl,
      show c*((c+2)^2*w^2)=w^2*(c*(c+2))*(c+2) by rw [Nat.pow_two (c+2)]; ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right h pp

theorem roughBlock {b d m P : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (l : 1<P) (o : P%2=1) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ u n r, Expansion (b+2*i+1) u n → r ∣ n → 1<r →
      Rough P r → df P^r<m^(3*P) := by
  let R := fun r => 1<r ∧ m^(3*P)≤df P^r
  by_cases any : ∃ r, R r
  · have min : ∃ r, R r ∧ ∀ k, R k → r≤k := by
      obtain ⟨r,hr⟩ := any
      induction r using Nat.strongRecOn with
      | ind r ih =>
        by_cases e : ∃ j, j<r ∧ R j
        · obtain ⟨j,lt,h⟩ := e
          exact ih j lt h
        exact ⟨r,hr,fun k h => Nat.le_of_not_gt (fun lt => e ⟨k,lt,h⟩)⟩
    obtain ⟨r,⟨hr,h⟩,least⟩ := min
    have light : ∃ i, 1≤i ∧ i<d ∧ ¬ Heavy P r (b+2*i+1) := by
      apply Classical.byContradiction
      intro miss
      have all : ∀ i, 1≤i → i<d → Heavy P r (b+2*i+1) :=
        fun i li hi => Classical.byContradiction (fun x => miss ⟨i,li,hi,x⟩)
      obtain ⟨F,pf,k,lt⟩ := along rep.2.1 hr rep.2.2.1 all
      rw [rep.2.2.2.2.2] at k lt
      have low := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by have := rep.1; omega : 0<b+2*d)) lt
      exact Nat.not_le_of_lt (costOfKeep l o hr (chainHead rep) pf k low) h
    obtain ⟨i,li,hi,a⟩ := light
    refine ⟨i,li,hi,?_⟩
    intro u n k ex dv big s
    exact Nat.lt_of_not_ge (fun e => a ⟨u,n,k,ex,dv,least _ ⟨big,e⟩,s⟩)
  exact ⟨1,Nat.le_refl _,rep.2.2.1,fun _ _ r _ _ big _ =>
    Nat.lt_of_not_ge (fun h => any ⟨r,big,h⟩)⟩

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.roughPair
#print axioms DoubleFactorial.Odd.Lucas.roughBlock
