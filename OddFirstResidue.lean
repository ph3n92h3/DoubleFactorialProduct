import OddMassSplit

/-! Scope of the index-one argument. Fixed congruence conditions on a pair,
    even with an arbitrarily large lower bound, cannot forbid index one.
    The construction deliberately violates an upper bound on prime support. -/

namespace DoubleFactorial.Odd.Lucas
open Rank Uniform

private theorem liftPrime {M K : Nat} (m : 0<M) (k : 3≤K) :
    ∃ p h, PrimeDivisor p ∧ K<p ∧ 2*M*df (2*K+1)+1=p*h := by
  have pos := Nat.mul_pos (show 0<2*M by omega) (DoubleFactorial.pos (2*K+1))
  have odd : (2*M*df (2*K+1)+1)%2=1 := by rw [Nat.mul_assoc]; omega
  obtain ⟨p,l,pr,h,e⟩ := indexPrime odd (by omega)
  have hit : p ∣ 2*M*df (2*K+1)+1 := ⟨h,e⟩
  have op : p%2=1 := by
    apply Classical.byContradiction
    intro even
    have := Nat.dvd_trans (by omega : 2 ∣ p) hit
    omega
  refine ⟨p,h,pr,?_,e⟩
  apply Nat.lt_of_not_ge
  intro small
  have d := element op (by omega : (2*K+1)%2=1) (by omega)
  have one := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd d (2*M))).mpr hit)
  omega

/-- A prescribed odd residue has arbitrarily large representatives z for
    which z+1 has no Pell expansion of index > 1 in any square class. -/
theorem firstInEveryResidue {a M : Nat} (oa : a%2=1) (pm : 0<M) (N : Nat) :
    ∃ z p, N<z ∧ z%2=1 ∧ z%M=a%M ∧ PrimeDivisor p ∧ N<p ∧
      Exact p 1 (z*(z+2)) ∧ ∀ u n, Expansion (z+1) u n → n=1 := by
  let L := 2*M+2
  let K := L*L+L+N+3
  obtain ⟨p,h,pr,big,eq⟩ := liftPrime (M:=M) (K:=K) pm (by unfold K; omega)
  have hi : L*L<p ∧ L<p ∧ N<p ∧ 3<p := by unfold K at big; omega
  let r := (h*a)%(2*M)
  let z := p*r
  have mod : z%(2*M)=a%(2*M) := by
    unfold z r
    rw [Nat.mul_mod_mod,←Nat.mul_assoc,←eq,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_left]
  have oz : z%2=1 := by
    rw [←Nat.mod_mod_of_dvd z (Nat.dvd_mul_right 2 M),mod,
      Nat.mod_mod_of_dvd a (Nat.dvd_mul_right 2 M),oa]
  have mz : z%M=a%M := by
    rw [←Nat.mod_mod_of_dvd z (Nat.dvd_mul_left M 2),mod,
      Nat.mod_mod_of_dvd a (Nat.dvd_mul_left M 2)]
  have hr : r<2*M := Nat.mod_lt _ (by omega)
  have pos : 0<r := by
    apply Classical.byContradiction
    intro zero
    rw [show z=0 by unfold z; rw [show r=0 by omega,Nat.mul_zero]] at oz
    contradiction
  have lz : p≤z := Nat.le_mul_of_pos_right _ pos
  have dv : p ∣ z := ⟨r,rfl⟩
  have cr : p.Coprime r := (pr.2 r).resolve_left (fun h => by
    have := Nat.le_of_dvd pos h
    unfold L at hi
    omega)
  have cz : p.Coprime (z+2) := (pr.2 _).resolve_left (fun h => by
    have := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_iff_right dv).mpr h)
    omega)
  have one : Exact p 1 (z*(z+2)) := ⟨r*(z+2),by rw [Nat.pow_one,←Nat.mul_assoc],cr.mul_right cz⟩
  refine ⟨z,p,by omega,oz,mz,pr,hi.2.2.1,one,?_⟩
  intro u n ex
  have up : z+2≤p*L := by
    have t : z≤p*(2*M) := Nat.mul_le_mul_left p (Nat.le_of_lt hr)
    unfold L
    rw [Nat.mul_add]
    omega
  have mass : z*(z+2) ≤ p^3 := calc
    _ ≤ p*L*(p*L) := Nat.mul_le_mul (by omega) up
    _ = p*p*(L*L) := Nat.mul_mul_mul_comm _ _ _ _
    _ ≤ p*p*p := Nat.mul_le_mul_left _ (Nat.le_of_lt hi.1)
    _ = _ := by rw [Nat.pow_succ,Nat.pow_two]
  have miss : ¬3 ∣ p := by
    intro d
    rcases pr.2 3 with h | h
    · have := Nat.le_of_dvd (by decide : 0<3) h
      omega
    have := h.symm.eq_one_of_dvd d
    omega
  apply localFirst ex (by omega) (by grind : (z+1)*(z+1)=z*(z+2)+1)
    (by rw [Nat.mul_mod,oz,show (z+2)%2=1 by omega]) (Nat.dvd_mul_right_of_dvd dv _) miss mass
  intro q _ l _ d
  have e : q=p := by
    rcases pr.2 q with h|h
    · exact Nat.dvd_antisymm d h
    have := h.symm.eq_one_of_dvd d
    omega
  exact ⟨0,by rw [e]; exact one⟩

/-- Even all *exact* orders at the primes of an odd target W, combined
    with index one, allow arbitrarily large pairs. The extra cofactor is
    nontrivial and coprime to the target. -/
theorem firstWithOrders {W : Nat} (o : W%2=1) (l : 1<W) (N : Nat) :
    ∃ z k, N<z ∧ z%2=1 ∧ 1<k ∧ W.Coprime k ∧ z*(z+2)=W*k ∧
      (∀ q e, q ∣ W → Exact q e W → Exact q e (z*(z+2))) ∧
      ∀ u n, Expansion (z+1) u n → n=1 := by
  have big : W<W*W := by
    have h := Nat.mul_lt_mul_of_pos_left l (show 0<W by omega)
    rwa [Nat.mul_one] at h
  obtain ⟨z,_,a,b,c,_,_,_,f⟩ := firstInEveryResidue o (by omega : 0<W*W) N
  let j := z/(W*W)
  have h : z=W*(1+W*j) := by
    rw [Nat.mod_eq_of_lt big] at c
    have id := Nat.mod_add_div z (W*W)
    rw [c] at id
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
    exact id.symm
  have r : W.Coprime (1+W*j) := by
    unfold Nat.Coprime
    rw [Nat.gcd_add_mul_left_right,Nat.gcd_one_right]
  have t : W.Coprime (z+2) := by
    have two := ((Orders.two.2 W).resolve_left (by omega)).symm
    unfold Nat.Coprime at *
    rw [Nat.add_comm z,h,Nat.gcd_add_mul_left_right,two]
  let k := (1+W*j)*(z+2)
  have ck : W.Coprime k := r.mul_right t
  have pk : 1<k := by
    have u : z+2≤k := Nat.le_mul_of_pos_left _ (by omega : 0<1+W*j)
    omega
  have eq : z*(z+2)=W*k := by
    unfold k
    rw [←Nat.mul_assoc,←h]
  refine ⟨z,k,a,b,pk,ck,eq,?_,f⟩
  intro q e d ex
  have ez : Exact q 0 k := ⟨k,by simp,Nat.Coprime.coprime_dvd_left d ck⟩
  rw [eq]
  exact ex.mul ez

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.firstInEveryResidue
#print axioms DoubleFactorial.Odd.Lucas.firstWithOrders
