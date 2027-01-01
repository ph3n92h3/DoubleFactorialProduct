import upstream.SharedNorm
import OddRadical

/-! Simultaneous support of odd valuations, without a height input. -/
namespace DoubleFactorial.Odd.Classes

/-- Even after discarding the full support of R, no one prime can
    account for all remaining odd orders. -/
theorem avoidSupport {b m R : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (pos : 0<R) (size : 65*R≤m) (p : ℕ) :
    ∃ q e : ℕ, q.Prime ∧ q≤m ∧ q≠p ∧ ¬q ∣ R ∧ Rank.Exact q (2*e+1) (value (m::xs)) := by
  obtain ⟨D,y,pd,py,f,sf⟩ := Nat.sq_mul_squarefree_of_pos (positive (m::xs))
  have eq : value (m::xs)=D*(y*y) := by rw [←f,Nat.pow_two,Nat.mul_comm]
  let P := if 0<p ∧ p≤m then p else 1
  have hp : 0<P ∧ P≤m := by unfold P; split <;> omega
  have miss : ¬D ∣ R*P := by
    intro d
    obtain ⟨u,v,du,dv,e⟩ := Nat.dvd_mul.mp d
    have a := Nat.le_of_dvd pos du
    have c := Nat.le_of_dvd hp.1 dv
    have t := allSplits (u:=u) (v:=v) (y:=y) rep (by rw [e,eq])
    split at t <;> omega
  have nz : R*P≠0 := (Nat.mul_pos pos hp.1).ne'
  have empty : ¬D.primeFactors ⊆ (R*P).primeFactors := by
    rw [←Nat.prod_primeFactors_dvd_iff nz,Nat.prod_primeFactors_of_squarefree sf]
    exact miss
  obtain ⟨q,hq,notin⟩ := Finset.not_subset.mp empty
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
  have avoid : ¬q ∣ R*P := fun hit => notin (Nat.mem_primeFactors.mpr ⟨pr,hit,nz⟩)
  have oq : q%2=1 := by
    have ob := rep.2.1
    have h : (b+2)*(b+2+2)=value (m::xs) := by
      rw [←rep.2.2.2.2.2,block,block,block,Nat.mul_one,Nat.mul_comm]
    have md := adjacentClass (by omega : (b+2)%2=1) (h.trans eq)
    by_contra even
    have := Nat.dvd_trans (by omega : 2 ∣ q) d
    omega
  have pp : PrimeDivisor q :=
    ⟨pr.pos,fun a => or_iff_not_imp_left.mpr (fun h => pr.coprime_iff_not_dvd.mpr h)⟩
  obtain ⟨lm,om,_,tail⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨lm,om,Nat.le_refl _,tail⟩
  have le := Uniform.primeCap pp pr.one_lt oq ch
    (by rw [eq]; exact Nat.dvd_mul_right_of_dvd d _)
  have ne : q≠p := by
    intro h
    have : P=q := by unfold P; rw [←h,ite_eq_left ⟨pr.pos,le⟩]
    exact avoid (by rw [this]; exact Nat.dvd_mul_left _ _)
  obtain ⟨k,h⟩ := d
  have cop := (pp.2 k).resolve_left fun t =>
    Nat.squarefree_iff_prime_squarefree.mp sf q pr (by rw [h]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) t)
  have one : Rank.Exact q 1 D := ⟨k,by rw [Nat.pow_one,h],cop⟩
  obtain ⟨e,j⟩ := Uniform.exactAt pp pr.one_lt y py
  refine ⟨q,e,pr,le,ne,fun hit => avoid (Nat.dvd_mul_right_of_dvd hit _),?_⟩
  rw [eq,←Nat.pow_two,Nat.add_comm (2*e)]
  exact one.mul (j.pow 2)

/-- The two primes are simultaneously above an arbitrary threshold H. -/
theorem twoAbove {b m H : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (size : 65*4^H≤m) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ H<p ∧ H<q ∧ p≤m ∧ q≤m ∧
      Rank.Exact p (2*e+1) (value (m::xs)) ∧ Rank.Exact q (2*f+1) (value (m::xs)) := by
  obtain ⟨R,pos,le,key⟩ := Uniform.primeCover H
  have s : 65*R≤m := by omega
  have high (p : ℕ) (pr : p.Prime) (miss : ¬p ∣ R) : H<p := by
    have pp : PrimeDivisor p :=
      ⟨pr.pos,fun a => or_iff_not_imp_left.mpr (fun h => pr.coprime_iff_not_dvd.mpr h)⟩
    exact Nat.lt_of_not_ge fun l => miss (key p pp pr.one_lt l)
  obtain ⟨p,e,pp,lp,_,mp,ep⟩ := avoidSupport rep pos s 1
  obtain ⟨q,f,pq,lq,ne,mq,eq⟩ := avoidSupport rep pos s p
  exact ⟨p,q,e,f,pp,pq,Ne.symm ne,high p pp mp,high q pq mq,lp,lq,ep,eq⟩

end DoubleFactorial.Odd.Classes
#print axioms DoubleFactorial.Odd.Classes.avoidSupport
#print axioms DoubleFactorial.Odd.Classes.twoAbove
