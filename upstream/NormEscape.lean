import upstream.JacobiClass
import OddEscape
import OddNorm

/-! A positive definite norm equation forces an odd-order prime outside
    the support of the adjacent product, even at Pell index one. -/

open scoped NumberTheorySymbols
namespace DoubleFactorial.Odd.Classes

private theorem noNegative {p : ℕ} {a : ℤ} (hp : p.Prime)
    {x y : ℕ} (co : y.Coprime p) (div : (p:ℤ) ∣ (x:ℤ)^2 - a*(y:ℤ)^2) :
    J(a | p) ≠ -1 := by
  intro h
  let _ : Fact p.Prime := ⟨hp⟩
  have e := (jacobiSym.prime_dvd_of_eq_neg_one h div).2
  exact hp.coprime_iff_not_dvd.mp co.symm (Int.natCast_dvd_natCast.mp e)

/-- The two signs imposed by an auxiliary norm contradict the two
    alternatives of the simultaneous character test. -/
theorem normMissing {z D y Q x s t : ℕ} (oz : z%2=1) (eq : z*(z+2)=D*(y*y))
    (md : Q%8=5) (co : D.Coprime (Q*t)) (cs : s.Coprime Q)
    (norm : x^2+D*s^2=Q*t^2) : ¬Q ∣ z*(z+2) := by
  intro hit
  have n : (x:ℤ)^2 + D*(s:ℤ)^2 = Q*(t:ℤ)^2 := by exact_mod_cast norm
  rcases probe oz eq hit (co.coprime_dvd_right (Nat.dvd_mul_right Q t)) (.inl md) with
    ⟨p,hp,d,neg⟩ | ⟨p,hp,d,neg⟩
  · have op : Odd p := hp.odd_of_ne_two (by
      intro h
      rw [h] at d
      have dz := Nat.dvd_trans (Nat.dvd_mul_right_of_dvd d (y*y)) (dvd_of_eq eq.symm)
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,oz,show (z+2)%2=1 by omega] at dz
      contradiction)
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' op (by omega : Q%4=1)] at neg
    have ct := (co.coprime_dvd_right (Nat.dvd_mul_left t Q)).symm.coprime_dvd_right d
    apply noNegative hp (x:=x) ct _ neg
    rw [show (x:ℤ)^2 - Q*(t:ℤ)^2 = -(D*(s:ℤ)^2) by omega]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr d) _)
  apply noNegative hp (x:=x) (cs.coprime_dvd_right d) _ neg
  rw [neg_mul,sub_neg_eq_add,n]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr d) _

private theorem asPrime {p : ℕ} (h : PrimeDivisor p) (l : 1<p) : p.Prime := by
  apply Nat.prime_def.mpr
  refine ⟨l,?_⟩
  intro m d
  rcases h.2 m with k | k
  · exact .inr (Nat.dvd_antisymm d k)
  exact .inl (k.symm.eq_one_of_dvd d)

private theorem outside {E w : ℕ} (he : 0<E) (free : ∀ p, 1<p → ¬p*p ∣ E)
    (miss : ¬E ∣ w) : ∃ p, p.Prime ∧ p ∣ E ∧ ¬p ∣ w := by
  by_contra none
  apply miss
  apply dividesOfAllOrders he
  intro p h pr dv
  have sub : p ∣ w := Classical.byContradiction fun no => none ⟨p,asPrime pr h,dv,no⟩
  obtain ⟨k,eq⟩ := dv
  have cop := (pr.2 k).resolve_left fun u =>
    free p h (by rw [eq]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) u)
  exact ⟨1,⟨k,by rw [Nat.pow_one,eq],cop⟩,by rw [Nat.pow_one]; exact sub⟩

private theorem oddSquare {h : ℕ} (oh : h%2=1) : h*h%8=1 := by
  rw [Nat.mul_mod]
  rcases (show h%8=1 ∨ h%8=3 ∨ h%8=5 ∨ h%8=7 by omega) with a|a|a|a <;> rw [a]

/-- There is a prime of odd order outside the pair. Only its presence
    in the pair matters, even if its multiplicity in Q is arbitrarily large. -/
theorem normEscape {z D y Q x s t : ℕ} (oz : z%2=1) (eq : z*(z+2)=D*(y*y))
    (md : Q%8=5) (co : D.Coprime (Q*t)) (cs : s.Coprime Q)
    (norm : x^2+D*s^2=Q*t^2) :
    ∃ p e : ℕ, p.Prime ∧ p%2=1 ∧ Rank.Exact p (2*e+1) Q ∧ ¬p ∣ z*(z+2) := by
  obtain ⟨E,h,pe,ph,form,free⟩ := Uniform.squarePart Q (by omega)
  have sub : E ∣ Q := ⟨h*h,form⟩
  have odd : h%2=1 := by
    by_contra even
    have d : 2 ∣ h := by omega
    have : 2 ∣ Q := by rw [form]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd d _) _
    omega
  have me : E%8=5 := by
    rw [form,Nat.mul_mod,oddSquare odd,Nat.mul_one,Nat.mod_mod] at md
    exact md
  have ce : D.Coprime (E*(h*t)) := co.coprime_dvd_right (by
    rw [form,←Nat.mul_assoc E h t,←Nat.mul_assoc E h h]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_right _ _) (Nat.dvd_refl _))
  have prod : x^2+D*s^2=E*(h*t)^2 := by
    rw [norm,form,mul_pow,←pow_two h,Nat.mul_assoc]
  obtain ⟨p,pr,d,miss⟩ := outside pe free (normMissing oz eq me ce (cs.coprime_dvd_right sub) prod)
  have op : p%2=1 := by
    by_contra even
    have := Nat.dvd_trans (by omega : 2 ∣ p) d
    omega
  have pp : PrimeDivisor p :=
    ⟨pr.pos,fun u => or_iff_not_imp_left.mpr (fun a => pr.coprime_iff_not_dvd.mpr a)⟩
  obtain ⟨e,j⟩ := Uniform.exactAt pp pr.one_lt h ph
  obtain ⟨k,ek⟩ := d
  have cp := (pp.2 k).resolve_left fun u =>
    free p pr.one_lt (by rw [ek]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) u)
  have one : Rank.Exact p 1 E := ⟨k,by rw [Nat.pow_one,ek],cp⟩
  refine ⟨p,e,pr,op,?_,miss⟩
  rw [form,←Nat.pow_two,Nat.add_comm (2*e)]
  exact one.mul (j.pow 2)

theorem normAboveHead {b m D y Q x s t : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (eq : value (m::xs)=D*(y*y)) (md : Q%8=5) (co : D.Coprime (Q*t))
    (cs : s.Coprime Q) (norm : x^2+D*s^2=Q*t^2) :
    ∃ p e : ℕ, p.Prime ∧ m<p ∧ Rank.Exact p (2*e+1) Q := by
  have ob := rep.2.1
  have h : (b+2)*(b+2+2)=value (m::xs) := by
    rw [←rep.2.2.2.2.2,block,block,block,Nat.mul_one,Nat.mul_comm]
  obtain ⟨p,e,pr,op,order,miss⟩ :=
    normEscape (by omega : (b+2)%2=1) (h.trans eq) md co cs norm
  refine ⟨p,e,pr,?_,order⟩
  apply Nat.lt_of_not_ge
  intro le
  rw [h] at miss
  exact miss (Nat.dvd_mul_right_of_dvd (element op rep.2.2.2.2.1.2.1 le) (value xs))

/-- For each adjacent window, the odd part on an entire progression
    has an odd-order prime missing from that window. -/
theorem windowProgression {z D y : ℕ} (oz : z%2=1) (eq : z*(z+2)=D*(y*y)) :
    ∃ s t : ℕ, s%2=1 ∧ s<64 ∧ (t=2 ∨ t=4) ∧ ∀ j : ℕ,
      ∃ Q p e : ℕ, 1+D*(s+64*j)^2=Q*t^2 ∧ Q%8=5 ∧
        p.Prime ∧ p%2=1 ∧ Rank.Exact p (2*e+1) Q ∧ ¬p ∣ z*(z+2) := by
  obtain ⟨s,t,o,l,c,f⟩ := normProgression (adjacentClass oz eq)
  refine ⟨s,t,o,l,c,fun j => ?_⟩
  obtain ⟨Q,md,co,cs,h⟩ := f j
  obtain ⟨p,e,a⟩ := normEscape oz eq md co cs h
  exact ⟨Q,p,e,h,md,a⟩

theorem pairProgression {b m D y : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (eq : value (m::xs)=D*(y*y)) :
    ∃ s t : ℕ, s%2=1 ∧ s<64 ∧ (t=2 ∨ t=4) ∧ ∀ j : ℕ,
      ∃ Q p e : ℕ, 1+D*(s+64*j)^2=Q*t^2 ∧ Q%8=5 ∧
        p.Prime ∧ m<p ∧ Rank.Exact p (2*e+1) Q := by
  have ob := rep.2.1
  have h : (b+2)*(b+2+2)=value (m::xs) := by
    rw [←rep.2.2.2.2.2,block,block,block,Nat.mul_one,Nat.mul_comm]
  obtain ⟨s,t,o,l,c,f⟩ := normProgression (adjacentClass (by omega : (b+2)%2=1) (h.trans eq))
  refine ⟨s,t,o,l,c,fun j => ?_⟩
  obtain ⟨Q,md,co,cs,n⟩ := f j
  obtain ⟨p,e,a⟩ := normAboveHead rep eq md co cs n
  exact ⟨Q,p,e,n,md,a⟩

/-- At arbitrary length a prime in the initial support picks a single
    window excluding the norm equation for every choice of square class. -/
theorem blockNorm {b d m q : ℕ} {xs : List ℕ} (rep : Represents b d (m::xs))
    (pr : q.Prime) (md : q%8=5) (le : q≤m) :
    ∃ i, 1 ≤ i ∧ i < d ∧ q ∣ (b+2*i)*(b+2*i+2) ∧
      ∀ D y x s t : ℕ, (b+2*i)*(b+2*i+2)=D*(y*y) →
        D.Coprime (q*t) → s.Coprime q → x^2+D*s^2 ≠ q*t^2 := by
  have pp : PrimeDivisor q :=
    ⟨pr.pos,fun u => or_iff_not_imp_left.mpr (fun a => pr.coprime_iff_not_dvd.mpr a)⟩
  have oq : q%2=1 := by omega
  have dv : q ∣ block b d := by
    rw [rep.2.2.2.2.2]
    exact Nat.dvd_mul_right_of_dvd (element oq rep.2.2.2.2.1.2.1 le) (value xs)
  obtain ⟨i,l,h,hit,_⟩ := Uniform.localObstruction rep pp oq pr.one_lt dv pp oq pr.one_lt (Nat.le_refl _)
  refine ⟨i,l,h,hit,?_⟩
  intro D y x s t eq co cs norm
  have ob := rep.2.1
  exact normMissing (by omega : (b+2*i)%2=1) eq md co cs norm hit

end DoubleFactorial.Odd.Classes
#print axioms DoubleFactorial.Odd.Classes.normMissing
#print axioms DoubleFactorial.Odd.Classes.normEscape
#print axioms DoubleFactorial.Odd.Classes.normAboveHead
#print axioms DoubleFactorial.Odd.Classes.windowProgression
#print axioms DoubleFactorial.Odd.Classes.pairProgression
#print axioms DoubleFactorial.Odd.Classes.blockNorm
