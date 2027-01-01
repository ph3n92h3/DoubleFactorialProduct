import upstream.JacobiClass
import Mathlib.Data.Nat.Squarefree
import OddNorm
import OddMoving

/-! A norm obstruction allowing ramification. The modulus need not be
    coprime to the squarefree coefficient of the Pell equation. -/
open scoped NumberTheorySymbols
open ZMod

namespace DoubleFactorial.Odd.Classes

private theorem fromProduct {a b c : ℤ} (ha : a^2=1) (h : a*b=c) : b=a*c := by
  rw [←h,←mul_assoc,←pow_two,ha,one_mul]

private theorem posSquare {a b : ℤ} (ha : a^2=1) (h : a=b^2) : a=1 := by
  rcases sq_eq_one_iff.mp ha with e|e
  · exact e
  have := sq_nonneg b
  omega

private theorem reducePlus {x D Q t m : ℕ} (eq : x^2+D=Q*t^2)
    (dv : m ∣ D) (ct : t.Coprime m) (cq : Q.Coprime m) : J(Q | m)=1 := by
  have n : (x:ℤ)^2 + D = Q*(t:ℤ)^2 := by exact_mod_cast eq
  have e : J(Q*(t:ℤ)^2 | m) = J((x:ℤ)^2 | m) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show (x:ℤ)^2-Q*(t:ℤ)^2 = -(D:ℤ) by omega]
    exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr dv)
  rw [jacobiSym.mul_left,jacobiSym.pow_left,symbolSquare ct,mul_one,jacobiSym.pow_left] at e
  exact posSquare (symbolSquare cq) e

theorem reduceMinus {x R S Q t B : ℕ} (eq : x^2+R*S=Q*t^2)
    (dv : B ∣ Q) (cr : R.Coprime B) (cs : S.Coprime B) :
    J(S | B)=J(-(R:ℤ) | B) := by
  have n : (x:ℤ)^2 + R*(S:ℤ) = Q*(t:ℤ)^2 := by exact_mod_cast eq
  have e : J(S * (-(R:ℤ)) | B) = J((x:ℤ)^2 | B) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [mul_neg,sub_neg_eq_add,mul_comm (S:ℤ),n]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dv) _
  rw [jacobiSym.mul_left,jacobiSym.pow_left] at e
  have sr : J(-(R:ℤ) | B)^2=1 := by
    apply jacobiSym.sq_one
    rw [Int.neg_gcd,Int.gcd_natCast_natCast]
    exact cr
  have h := posSquare (by rw [mul_pow,symbolSquare cs,sr,mul_one]) e
  simpa only [mul_one] using (fromProduct (symbolSquare cs) h).symm

private theorem sharedSign {G A S N w t : ℕ}
    (eq : G*w^2+A*S=N*t^2) (cg : G.Coprime (A*S)) (ct : t.Coprime G) :
    J(S | G) = J(A | G)*J(N | G) := by
  have h : (G:ℤ)*(w:ℤ)^2 + A*(S:ℤ) = N*(t:ℤ)^2 := by exact_mod_cast eq
  have e : J(A*(S:ℤ) | G)=J(N*(t:ℤ)^2 | G) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show N*(t:ℤ)^2 - A*(S:ℤ)=G*(w:ℤ)^2 by omega]
    exact dvd_mul_right _ _
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,symbolSquare ct,mul_one] at e
  exact fromProduct (symbolSquare (cg.coprime_dvd_right (Nat.dvd_mul_right A S)).symm) e

private theorem groupSymbols (a b c d e : ℤ) :
    a*b*(c*(d*e))=a*e*(c*(d*b)) := by ac_rfl

private theorem combineSign {G A S N : ℕ} (md : (G*N)%8=5)
    (cn : G.Coprime N) (oa : A%2=1)
    (h : J(S | G)=J(A | G)*J(N | G)) (k : J((G*N:ℕ) | A)=1) :
    J(S | G)*J(-((G*A:ℕ):ℤ) | N)=1 := by
  obtain ⟨og,on'⟩ := oddProduct (a:=G) (b:=N) (by omega)
  have o := Nat.odd_iff.mpr on'
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega : (G*N)%4=1)
    (Nat.odd_iff.mpr oa),jacobiSym.mul_right' _ (by omega : G≠0) (by omega : N≠0)] at k
  have sg : χ₄ N ^ 2 = 1 := by
    rcases Nat.odd_mod_four_iff.mp on' with e|e
    · rw [χ₄_nat_one_mod_four e]; decide
    rw [χ₄_nat_three_mod_four e]; decide
  rw [h,jacobiSym.neg _ o,Nat.cast_mul,jacobiSym.mul_left]
  calc
    _ = (J(A | G)*J(A | N))*(χ₄ N*(J(G | N)*J(N | G))) := groupSymbols _ _ _ _ _
    _ = 1 := by rw [k,twist md cn og on',one_mul,←pow_two,sg]

/-- Split R and L at their gcd. Only here can a prime divide both
    the coefficient and the modulus on the lower side. -/
theorem ramifiedSign {R S L M x t : ℕ}
    (sf : Squarefree (R*S)) (ct : t.Coprime (R*S))
    (rm : R.Coprime M) (sl : S.Coprime L) (orr : R%2=1)
    (md : (L*M)%8=5) (norm : x^2+R*S=L*M*t^2) :
    J(S | L)*J(-(R:ℤ) | M)=1 := by
  let G := Nat.gcd R L
  let A := R/G
  let B := L/G
  let N := B*M
  have pg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have r : G*A=R := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have l : G*B=L := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have d : G*(A*S)=R*S := by rw [←Nat.mul_assoc,r]
  have q : G*N=L*M := by unfold N; rw [←Nat.mul_assoc,l]
  have hsf : Squarefree (G*(A*S)) := by rw [d]; exact sf
  have cg := Nat.coprime_of_squarefree_mul hsf
  have dg : G ∣ R*S := ⟨A*S,d.symm⟩
  have dv : G ∣ x := by
    have dvd := (Nat.dvd_add_iff_left dg).mpr (show G ∣ x^2+R*S by
      rw [norm,←q]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right G N) _)
    exact ((Nat.squarefree_mul_iff.mp hsf).2.1.dvd_pow_iff_dvd (by decide : 2≠0)).mp dvd
  obtain ⟨w,xw⟩ := dv
  have eq : G*w^2+A*S=N*t^2 := by
    apply Nat.eq_of_mul_eq_mul_left pg
    rw [Nat.mul_add,←Nat.mul_assoc G G,d,←Nat.mul_assoc G N,q,←norm,xw,mul_pow,Nat.pow_two G]
  have cn : G.Coprime N := by
    have cx : G.Coprime (N*t^2) := by
      rw [←eq,Nat.add_comm]
      unfold Nat.Coprime at *
      rw [Nat.gcd_add_mul_left_right,cg]
    exact cx.coprime_dvd_right (Nat.dvd_mul_right N _)
  have ab : A.Coprime B := Nat.coprime_div_gcd_div_gcd pg
  have ar : A ∣ R := ⟨G,by rw [Nat.mul_comm,r]⟩
  have bl : B ∣ L := ⟨G,by rw [Nat.mul_comm,l]⟩
  have ad : A ∣ R*S := Nat.dvd_mul_right_of_dvd ar _
  have qa : (L*M).Coprime A := by
    rw [←q]
    exact (cg.coprime_dvd_right (Nat.dvd_mul_right A S)).mul_left
      (ab.symm.mul_left (rm.coprime_dvd_left ar).symm)
  have rb : R.Coprime B := by
    rw [←r]
    exact (cn.coprime_dvd_right (Nat.dvd_mul_right B M)).mul_left ab
  have i := reduceMinus norm (Nat.dvd_mul_right_of_dvd bl _) rb (sl.coprime_dvd_right bl)
  have j := sharedSign eq cg (ct.coprime_dvd_right dg)
  have k := reducePlus norm ad (ct.coprime_dvd_right ad) qa
  rw [←q] at k
  have a := combineSign (by rw [q]; exact md : (G*N)%8=5) cn
    (oddProduct (show G*A%2=1 by rw [r]; exact orr)).2 j k
  rw [r] at a
  have pb : B≠0 := by intro e; rw [←l,e,Nat.mul_zero,Nat.zero_mul] at md; contradiction
  have pm : M≠0 := by intro e; rw [e,Nat.mul_zero] at md; contradiction
  rw [←l,jacobiSym.mul_right' _ pg.ne' pb,i,mul_assoc,←jacobiSym.mul_right' _ pb pm]
  exact a

private theorem firstNegative {z D y Q x t : ℕ} (oz : z%2=1) (eq : z*(z+2)=D*(y*y))
    (sf : Squarefree D) (md : Q%8=5) (sq : Squarefree Q)
    (norm : x^2+D=Q*t^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ p.Coprime z ∧ J(2 * (-(z:ℤ)) | p) = -1 := by
  have ct : t.Coprime D := by
    apply Nat.coprime_of_dvd
    intro p pr dt dd
    have dv : p*p ∣ x^2+D := by
      rw [norm,Nat.pow_two t]
      exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul dt dt) _
    have dx : p ∣ x := pr.dvd_of_dvd_pow ((Nat.dvd_add_iff_left dd).mpr
      (Nat.dvd_trans (Nat.dvd_mul_right p p) dv) : p ∣ x^2)
    have xx : p*p ∣ x^2 := by rw [Nat.pow_two]; exact Nat.mul_dvd_mul dx dx
    exact Nat.squarefree_iff_prime_squarefree.mp sf p pr ((Nat.dvd_add_iff_right xx).mpr dv)
  have cop : z.Coprime (z+2) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ⟨z/2,by omega⟩
  obtain ⟨R,S,A,B,u,v,de,one,left,right⟩ := splitProduct (a:=z) (b:=z+2) (Q:=D) (T:=1)
    (y:=y) (by omega) cop (by rw [Nat.mul_one]; exact eq)
  rw [Nat.dvd_one.mp (show A ∣ 1 from ⟨B,one⟩)] at left
  rw [Nat.dvd_one.mp (show B ∣ 1 from ⟨A,by rw [Nat.mul_comm]; exact one⟩)] at right
  let L := Q.gcd z
  let M := Q/L
  have dl : L ∣ z := Nat.gcd_dvd_right _ _
  have lm : L*M=Q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have cm : z.Coprime M := (Nat.coprime_div_gcd_of_squarefree sq (by omega : z≠0)).symm
  have dr : R ∣ z := by rw [left,Nat.mul_one]; exact Nat.dvd_mul_right _ _
  have ds : S ∣ z+2 := by rw [right,Nat.mul_one]; exact Nat.dvd_mul_right _ _
  have du : u ∣ z := by rw [left]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right u u) _
  have dv : v ∣ z+2 := by rw [right]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right v v) _
  have um := cm.coprime_dvd_left du
  have vl := (cop.symm.coprime_dvd_left dv).coprime_dvd_right dl
  have rm := cm.coprime_dvd_left dr
  have sl := (cop.symm.coprime_dvd_left ds).coprime_dvd_right dl
  have orr := (oddProduct (oddProduct (show R*1*(u*u)%2=1 by rw [←left]; exact oz)).1).1
  rw [de] at sf ct norm
  rw [←lm] at md norm
  have h := ramifiedSign sf ct rm sl orr md norm
  have b := (opposite dl (Nat.one_dvd (z+2))).2
  have a : J(z | M) = J(R | M) := by
    rw [removeSquare left um,Nat.cast_one,jacobiSym.one_left,mul_one]
  rw [removeSquare right vl,Nat.cast_one,jacobiSym.one_left,mul_one] at b
  obtain ⟨ol,om⟩ := oddProduct (a:=L) (b:=M) (by omega)
  have sign : J(2 | L*M) = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),χ₈_nat_eq_if_mod_eight,
      ite_eq_right (by omega),ite_eq_right (by omega)]
  have low : J(2 | L)*J(-(z:ℤ) | M) = 1 := by
    rw [b,jacobiSym.neg _ (Nat.odd_iff.mpr om),a,←jacobiSym.neg _ (Nat.odd_iff.mpr om),h]
  have c2 : Nat.Coprime 2 L := (Orders.two.2 L).resolve_left (by omega)
  have neg : J(2 * (-(z:ℤ)) | M) = -1 := by
    rw [jacobiSym.mul_left,←sign,jacobiSym.mul_right' _ (by omega : L≠0) (by omega : M≠0)]
    have e : J(2 | L)=J(-(z:ℤ) | M) := by
      have i := fromProduct (show J(2 | L)^2=1 from symbolSquare c2) low
      rw [mul_one] at i
      exact i.symm
    rw [e,mul_comm]
  obtain ⟨p,pr,d,n⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one neg
  exact ⟨p,pr,Nat.dvd_trans d ⟨L,by rw [Nat.mul_comm,lm]⟩,(cm.coprime_dvd_right d).symm,n⟩

/-- The same prime detects both signs. It divides the squarefree part
    of the auxiliary modulus, even when that modulus shares primes with D. -/
theorem forcedSigns {z D y Q x t : ℕ} (oz : z%2=1) (eq : z*(z+2)=D*(y*y))
    (sf : Squarefree D) (md : Q%8=5) (norm : x^2+D=Q*t^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Q ∧ ¬p ∣ z*(z+2) ∧
      J(2 * (-(z:ℤ)) | p) = -1 ∧ J(2 * ((z+2:ℕ):ℤ) | p) = -1 := by
  obtain ⟨E,h,_,_,form,free⟩ := Nat.sq_mul_squarefree_of_pos (show 0<Q by omega)
  have de : E ∣ Q := ⟨h^2,by rw [Nat.mul_comm,form]⟩
  have oh : h%2=1 := by
    have a := (oddProduct (a:=h^2) (b:=E) (by rw [form]; omega)).1
    rw [Nat.pow_two] at a
    exact (oddProduct a).1
  have hs : h^2%8=1 := by rw [Nat.pow_two]; exact oddSquareEight oh
  have r : E%8=5 := by
    rw [←form,Nat.mul_mod,hs,Nat.one_mul,Nat.mod_mod] at md
    exact md
  have n : x^2+D=E*(h*t)^2 := by rw [norm,←form,mul_pow,Nat.mul_comm (h^2),Nat.mul_assoc]
  obtain ⟨p,pr,d,cz,neg⟩ := firstNegative oz eq sf r free n
  have miss : ¬p ∣ z+2 := by
    intro dv
    have e : J(2 * (-(z:ℤ)) | p)=J((2:ℤ)^2 | p) := by
      apply jacobiSym.mod_left'
      apply Int.modEq_iff_dvd.mpr
      rw [show (2:ℤ)^2-2*(-(z:ℤ))=2*((z+2:ℕ):ℤ) by omega]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr dv) _
    rw [e,jacobiSym.pow_left] at neg
    have := sq_nonneg (J(2 | p))
    omega
  have pd := Nat.dvd_trans d de
  refine ⟨p,pr,pd,fun g => miss ((pr.dvd_mul.mp g).resolve_left
    (pr.coprime_iff_not_dvd.mp cz)),neg,?_⟩
  have aux : (x*y)^2+z*(z+2)=Q*(t*y)^2 := by
    rw [eq,mul_pow,mul_pow,Nat.pow_two y,←Nat.add_mul,norm,Nat.mul_assoc]
  have a := reduceMinus aux pd cz.symm (pr.coprime_iff_not_dvd.mpr miss).symm
  rw [jacobiSym.mul_left,a,←jacobiSym.mul_left,neg]

theorem noSharedNorm {z D y Q x t : ℕ} (oz : z%2=1) (eq : z*(z+2)=D*(y*y))
    (sf : Squarefree D) (md : Q%8=5) (norm : x^2+D=Q*t^2) : ¬Q ∣ z*(z+2) := by
  obtain ⟨p,_,d,miss,_⟩ := forcedSigns oz eq sf md norm
  exact fun sub => miss (Nat.dvd_trans d sub)

/-- At every length a small split forces a prime outside the window. -/
private theorem freeWindow {z u v y m : ℕ} (oz : z%2=1)
    (eq : z*(z+2)=u*v*(y*y)) (sf : Squarefree (u*v))
    (small : if u*v%8=3 then 49*u+v≤4*m else 961*u+v≤16*m) :
    ∃ p : ℕ, p.Prime ∧ p%2=1 ∧ p≤m ∧ ¬p ∣ z*(z+2) ∧
      J(2 * (-(z:ℤ)) | p) = -1 ∧ J(2 * ((z+2:ℕ):ℤ) | p) = -1 := by
  have md := adjacentClass oz eq
  have ou := (oddProduct (show (u*v)%2=1 by omega)).1
  obtain ⟨x,B,t,le,ob,_,r,_,n⟩ := splitNorm ou (Nat.coprime_of_squarefree_mul sf) md small
  obtain ⟨p,pr,d,miss,a⟩ := forcedSigns oz eq sf r n
  have du : u ∣ z*(z+2) := by rw [eq]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right u v) _
  have db := (pr.dvd_mul.mp d).resolve_left fun i => miss (Nat.dvd_trans i du)
  have op : p%2=1 := by
    by_contra bad
    have := Nat.dvd_trans (by omega : 2 ∣ p) db
    omega
  exact ⟨p,pr,op,Nat.le_trans (Nat.le_of_dvd (by omega : 0<B) db) le,miss,a⟩

/-- The split is arbitrary. Removing squares from u*v shrinks both factors
    and preserves the residue modulo eight. -/
theorem outsideWindowSigns {z u v y m : ℕ} (oz : z%2=1)
    (eq : z*(z+2)=u*v*(y*y))
    (small : if u*v%8=3 then 49*u+v≤4*m else 961*u+v≤16*m) :
    ∃ p : ℕ, p.Prime ∧ p%2=1 ∧ p≤m ∧ ¬p ∣ z*(z+2) ∧
      J(2 * (-(z:ℤ)) | p) = -1 ∧ J(2 * ((z+2:ℕ):ℤ) | p) = -1 := by
  have md := adjacentClass oz eq
  obtain ⟨ou,ov⟩ := oddProduct (a:=u) (b:=v) (by omega)
  obtain ⟨D,h,_,_,f,sf⟩ := Nat.sq_mul_squarefree_of_pos (show 0<u*v by omega)
  have oh : h%2=1 := by
    have a := (oddProduct (a:=h^2) (b:=D) (by rw [f]; omega)).1
    rw [Nat.pow_two] at a
    exact (oddProduct a).1
  have e8 : u*v%8 = D%8 := by
    rw [←f,Nat.pow_two,Nat.mul_mod,oddSquareEight oh,Nat.one_mul,Nat.mod_mod]
  obtain ⟨U,V,du,dv,d⟩ := Nat.dvd_mul.mp (show D ∣ u*v from ⟨h^2,by rw [Nat.mul_comm D (h^2),f]⟩)
  have lu := Nat.le_of_dvd (by omega : 0<u) du
  have lv := Nat.le_of_dvd (by omega : 0<v) dv
  have h' : z*(z+2)=U*V*((h*y)*(h*y)) := by
    rw [eq,←f,d,Nat.pow_two]
    ac_rfl
  apply freeWindow oz h' (by rw [d]; exact sf)
  rw [e8] at small
  rw [d]
  split at small <;> split <;> omega

theorem outsideWindow {z u v y m : ℕ} (oz : z%2=1)
    (eq : z*(z+2)=u*v*(y*y))
    (small : if u*v%8=3 then 49*u+v≤4*m else 961*u+v≤16*m) :
    ∃ p : ℕ, p.Prime ∧ p%2=1 ∧ p≤m ∧ ¬p ∣ z*(z+2) := by
  obtain ⟨p,pr,o,l,d,_⟩ := outsideWindowSigns oz eq small
  exact ⟨p,pr,o,l,d⟩

/-- Every factorization of the coefficient obeys a size inequality. -/
theorem allSplits {b m u v y : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (eq : value (m::xs)=u*v*(y*y)) :
    if u*v%8=3 then 4*m<49*u+v else 16*m<961*u+v := by
  have ob := rep.2.1
  have h : (b+2)*(b+2+2)=value (m::xs) := by
    rw [←rep.2.2.2.2.2,block,block,block,Nat.mul_one,Nat.mul_comm]
  by_contra bad
  have small : if u*v%8=3 then 49*u+v≤4*m else 961*u+v≤16*m := by
    by_cases key : u*v%8=3
    · rw [ite_eq_left key] at bad ⊢
      exact Nat.le_of_not_gt bad
    rw [ite_eq_right key] at bad ⊢
    exact Nat.le_of_not_gt bad
  obtain ⟨p,_,op,le,miss⟩ := outsideWindow (by omega : (b+2)%2=1) (h.trans eq) small
  rw [h] at miss
  exact miss (Nat.dvd_mul_right_of_dvd (element op rep.2.2.2.2.1.2.1 le) (value xs))

theorem largeKernel {b m D y : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (eq : value (m::xs)=D*(y*y)) (size : 65≤m) : m<D := by
  have h := allSplits (u:=1) (v:=D) (y:=y) rep (by rw [Nat.one_mul]; exact eq)
  split at h <;> omega

/-- One odd-order prime can be excluded arbitrarily in advance. -/
theorem otherOddOrder {b m : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (size : 65≤m) (p : ℕ) :
    ∃ q e : ℕ, q≠p ∧ 0<q ∧ q≤m ∧ 1<q ∧ q%2=1 ∧ PrimeDivisor q ∧
      Rank.Exact q (2*e+1) (value (m::xs)) := by
  obtain ⟨D,y,_,py,f,sf⟩ := Nat.sq_mul_squarefree_of_pos (positive (m::xs))
  have eq : value (m::xs)=D*(y*y) := by rw [←f,Nat.pow_two,Nat.mul_comm]
  have free : ∀ a : ℕ, 1<a → ¬a*a ∣ D := by
    intro a l h
    exact Nat.ne_of_gt l (Nat.isUnit_iff.mp (sf a h))
  have ob := rep.2.1
  have h : (b+2)*(b+2+2)=value (m::xs) := by
    rw [←rep.2.2.2.2.2,block,block,block,Nat.mul_one,Nat.mul_comm]
  have md := adjacentClass (by omega : (b+2)%2=1) (h.trans eq)
  obtain ⟨lm,om,_,tail⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨lm,om,Nat.le_refl _,tail⟩
  exact Uniform.nextPrime ch (by omega) (Nat.dvd_refl _) eq py md free (by decide : 0<1)
    (fun _ _ _ _ l => by omega) (by rw [Nat.one_mul]; exact largeKernel rep eq size) p

/-- A uniform exclusion of every prime coefficient. -/
theorem noPrimeClass {b m p y : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (size : 65≤m) (pr : PrimeDivisor p) : value (m::xs) ≠ p*(y*y) := by
  intro eq
  have ob := rep.2.1
  have h : (b+2)*(b+2+2)=value (m::xs) := by
    rw [←rep.2.2.2.2.2,block,block,block,Nat.mul_one,Nat.mul_comm]
  have md := adjacentClass (by omega : (b+2)%2=1) (h.trans eq)
  obtain ⟨lm,om,_,tail⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨lm,om,Nat.le_refl _,tail⟩
  have le := Uniform.primeCap pr (by omega) (by omega) ch (show p ∣ value (m::xs) from ⟨y*y,eq⟩)
  exact Nat.not_le_of_lt (largeKernel rep eq size) le

theorem twoOddOrders {b m : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs)) (size : 65≤m) :
    ∃ p q e f : ℕ, p≠q ∧ PrimeDivisor p ∧ 1<p ∧ p%2=1 ∧ p≤m ∧
      PrimeDivisor q ∧ 1<q ∧ q%2=1 ∧ q≤m ∧
      Rank.Exact p (2*e+1) (value (m::xs)) ∧ Rank.Exact q (2*f+1) (value (m::xs)) := by
  obtain ⟨p,e,_,_,lp,hp,op,pp,ep⟩ := otherOddOrder rep size 1
  obtain ⟨q,f,ne,_,lq,hq,oq,pq,eq⟩ := otherOddOrder rep size p
  exact ⟨p,q,e,f,Ne.symm ne,pp,hp,op,lp,pq,hq,oq,lq,ep,eq⟩

private theorem translateSign {p : ℕ} {r a : ℤ} (op : p%2=1)
    (hit : (p:ℤ) ∣ 2*r-a) (n : J(2*a | p) = -1) : J(r | p) = -1 := by
  have e : J(a | p)=J(2*r | p) := jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hit)
  have c2 : Nat.Coprime 2 p := (Orders.two.2 p).resolve_left (by omega)
  rw [jacobiSym.mul_left,e,jacobiSym.mul_left,←mul_assoc,←pow_two,
    show J(2 | p)^2=1 from symbolSquare c2,one_mul] at n
  exact n

/-- The missing prime reappears at a position j with two simultaneous
    nonresidue conditions. The signed displacement is j-i. -/
theorem displaced {b d i m u v y : ℕ} {xs : List ℕ} (rep : Represents b d (m::xs))
    (_l : 1 ≤ i) (_r : i < d) (eq : (b+2*i)*(b+2*i+2)=u*v*(y*y))
    (small : if u*v%8=3 then 49*u+v≤4*m else 961*u+v≤16*m) :
    ∃ p j : ℕ, p.Prime ∧ p%2=1 ∧ p≤m ∧ 1 ≤ j ∧ j ≤ d ∧ j≠i ∧ j≠i+1 ∧
      p ∣ b+2*j ∧ J((j:ℤ)-i | p) = -1 ∧ J(1-((j:ℤ)-i) | p) = -1 := by
  have ob := rep.2.1
  obtain ⟨p,pr,op,le,miss,a,k⟩ :=
    outsideWindowSigns (by omega : (b+2*i)%2=1) eq small
  have pp : PrimeDivisor p :=
    ⟨pr.pos,fun u => or_iff_not_imp_left.mpr (fun a => pr.coprime_iff_not_dvd.mpr a)⟩
  have dv : p ∣ block b d := by
    rw [rep.2.2.2.2.2]
    exact Nat.dvd_mul_right_of_dvd (element op rep.2.2.2.2.1.2.1 le) (value xs)
  obtain ⟨j,l,h,hit⟩ := Uniform.findTerm pp pr.one_lt dv
  refine ⟨p,j,pr,op,le,l,h,?_,?_,hit,?_,?_⟩
  · intro e
    rw [e] at hit
    exact miss (Nat.dvd_mul_right_of_dvd hit _)
  · intro e
    rw [show b+2*j=b+2*i+2 by omega] at hit
    exact miss (Nat.dvd_mul_left_of_dvd hit _)
  · apply translateSign op _ a
    rw [show 2*((j:ℤ)-i)- -((b+2*i:ℕ):ℤ)=((b+2*j:ℕ):ℤ) by omega]
    exact Int.natCast_dvd_natCast.mpr hit
  apply translateSign op _ k
  rw [show 2*(1-((j:ℤ)-i))-((b+2*i+2:ℕ):ℤ)= -((b+2*j:ℕ):ℤ) by omega]
  exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hit)

/-- In a triple the third term necessarily contains a prime 3 mod 8. -/
theorem tripleOutside {b i m u v y : ℕ} {xs : List ℕ} (rep : Represents b 3 (m::xs))
    (l : 1 ≤ i) (r : i < 3) (eq : (b+2*i)*(b+2*i+2)=u*v*(y*y))
    (small : if u*v%8=3 then 49*u+v≤4*m else 961*u+v≤16*m) :
    ∃ p : ℕ, p.Prime ∧ p%8=3 ∧ p≤m ∧ p ∣ b+2*(5-2*i) := by
  obtain ⟨p,j,pr,op,le,jl,jr,jne,jne',hit,a,k⟩ := displaced rep l r eq small
  have f : j=5-2*i := by omega
  have pair : J(-1 | p) = -1 ∧ J(2 | p) = -1 := by
    rcases (show (j:ℤ)-i = -1 ∨ (j:ℤ)-i=2 by omega) with t|t
    · rw [t] at a k
      rw [show (1:ℤ)- -1=2 by decide] at k
      exact ⟨a,k⟩
    rw [t] at a k
    rw [show (1:ℤ)-2= -1 by decide] at k
    exact ⟨k,a⟩
  obtain ⟨minus,two⟩ := pair
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr op)] at minus
  have mo : p%4=3 := by
    by_contra e
    rw [χ₄_nat_one_mod_four (by omega : p%4=1)] at minus
    contradiction
  have oe : p%8=3 := by
    by_contra e
    rw [jacobiSym.at_two (Nat.odd_iff.mpr op),χ₈_nat_eq_if_mod_eight,
      ite_eq_right (by omega),ite_eq_left (by omega)] at two
    contradiction
  exact ⟨p,pr,oe,le,by rw [←f]; exact hit⟩

end DoubleFactorial.Odd.Classes
#print axioms DoubleFactorial.Odd.Classes.noSharedNorm
#print axioms DoubleFactorial.Odd.Classes.outsideWindow
#print axioms DoubleFactorial.Odd.Classes.allSplits
#print axioms DoubleFactorial.Odd.Classes.largeKernel
#print axioms DoubleFactorial.Odd.Classes.otherOddOrder
#print axioms DoubleFactorial.Odd.Classes.forcedSigns
#print axioms DoubleFactorial.Odd.Classes.outsideWindowSigns
#print axioms DoubleFactorial.Odd.Classes.displaced
#print axioms DoubleFactorial.Odd.Classes.tripleOutside
#print axioms DoubleFactorial.Odd.Classes.noPrimeClass
#print axioms DoubleFactorial.Odd.Classes.twoOddOrders
