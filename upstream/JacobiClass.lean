import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import OddPell

/-! A simultaneous quadratic character obstruction at an arbitrary
    divisor of a moving square class. No height bound occurs. -/
open scoped NumberTheorySymbols
open ZMod

namespace DoubleFactorial.Odd
namespace Classes

theorem splitProduct {a b Q T y : Nat} (pa : 0<a) (co : a.Coprime b)
    (h : a*b=Q*T*(y*y)) :
    ∃ R S A B u v, Q=R*S ∧ T=A*B ∧ a=R*A*(u*u) ∧ b=S*B*(v*v) := by
  obtain ⟨R,S,ra,sb,e⟩ := Nat.dvd_mul.mp
    (show Q ∣ a*b by rw [h]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right Q T) _)
  obtain ⟨A,B,aa,bb,f⟩ := Nat.dvd_mul.mp
    (show T ∣ a*b by rw [h]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left T Q) _)
  obtain ⟨u,v,ua,vb,g⟩ := Nat.dvd_mul.mp
    (show y ∣ a*b by rw [h]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right y y) _)
  have prod : a*b=R*A*(u*u)*(S*B*(v*v)) := by rw [h,←e,←f,←g]; ac_rfl
  have c := ((co.coprime_dvd_left ra).mul_left (co.coprime_dvd_left aa)).mul_left
    ((co.coprime_dvd_left ua).mul_left (co.coprime_dvd_left ua))
  have d := ((co.coprime_dvd_right sb).mul_right (co.coprime_dvd_right bb)).mul_right
    ((co.coprime_dvd_right vb).mul_right (co.coprime_dvd_right vb))
  have l := c.dvd_of_dvd_mul_right (show R*A*(u*u) ∣ a*b from ⟨_,prod⟩)
  have r := d.dvd_of_dvd_mul_right (show a ∣ R*A*(u*u)*(S*B*(v*v)) from ⟨b,prod.symm⟩)
  have eq := Nat.dvd_antisymm r l
  refine ⟨R,S,A,B,u,v,e.symm,f.symm,eq,?_⟩
  rw [←eq] at prod
  exact Nat.eq_of_mul_eq_mul_left pa prod

theorem symbolSquare {a b : ℕ} (h : a.Coprime b) : J(a | b)^2 = 1 := by
  apply jacobiSym.sq_one
  rw [Int.gcd_natCast_natCast]
  exact h

theorem removeSquare {a R A u S : ℕ} (h : a=R*A*(u*u)) (co : u.Coprime S) :
    J(a | S) = J(R | S)*J(A | S) := by
  rw [h,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,jacobiSym.mul_left,
    jacobiSym.mul_left,jacobiSym.mul_left,← pow_two,symbolSquare co,mul_one]

theorem twist {R S : ℕ} (md : (R*S)%8=5) (co : R.Coprime S)
    (l : R%2=1) (r : S%2=1) :
    J(R | S)*J(S | R)=χ₄ S := by
  have qr := jacobiSym.quadratic_reciprocity_if l r
  have m : (R%4)*(S%4)%4=1 := by rw [←Nat.mul_mod]; omega
  rcases Nat.odd_mod_four_iff.mp r with s|s
  · rw [χ₄_nat_one_mod_four s,←qr,ite_eq_right (by omega),←pow_two,symbolSquare co.symm]
  have t : R%4=3 := by rw [s] at m; omega
  rw [χ₄_nat_three_mod_four s,←qr,ite_eq_left ⟨t,s⟩,neg_mul,←pow_two,symbolSquare co.symm]

theorem oddProduct {a b : ℕ} (h : (a*b)%2=1) : a%2=1 ∧ b%2=1 := by
  rw [Nat.mul_mod] at h
  by_cases k : a%2=0
  · rw [k,Nat.zero_mul] at h; contradiction
  rw [show a%2=1 by omega,Nat.one_mul,Nat.mod_mod] at h
  omega

theorem opposite {a R S : ℕ} (dr : R ∣ a) (ds : S ∣ a+2) :
    J(-2 | S)=J(a | S) ∧ J(2 | R)=J((a+2:ℕ) | R) := by
  have j : J(-2 | S)=J(a | S) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show (a:ℤ)- -2=↑(a+2:ℕ) by omega]
    exact Int.natCast_dvd_natCast.mpr ds
  have k : J(2 | R)=J((a+2:ℕ) | R) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show (↑(a+2:ℕ):ℤ)-2=a by omega]
    exact Int.natCast_dvd_natCast.mpr dr
  exact ⟨j,k⟩

/-- A signed product identity. All entries may vary with the pair. -/
private theorem partitionSign {a R S A B u v : ℕ}
    (oa : a%2=1) (co : a.Coprime (a+2)) (md : (R*S)%8=5) (ct : (R*S).Coprime (A*B))
    (l : a=R*A*(u*u)) (r : a+2=S*B*(v*v)) :
    J((R*S:ℕ) | A)*J((A*B:ℕ) | R) = -1 := by
  have dr : R ∣ a := by rw [l]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right R A) _
  have ds : S ∣ a+2 := by rw [r]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right S B) _
  have du : u ∣ a := by rw [l]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right u u) _
  have dv : v ∣ a+2 := by rw [r]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right v v) _
  have cs := (co.coprime_dvd_left dr).coprime_dvd_right ds
  have us := (co.coprime_dvd_left du).coprime_dvd_right ds
  have vr := (co.symm.coprime_dvd_left dv).coprime_dvd_right dr
  have ca := ct.symm.coprime_mul_right.coprime_mul_right_right
  obtain ⟨or',os⟩ := oddProduct (a:=R) (b:=S) (by omega)
  have hs := Nat.odd_iff.mpr os
  have pr : R≠0 := by omega
  have ps : S≠0 := by omega
  obtain ⟨j,k⟩ := opposite dr ds
  have two : J(2 | R*S) = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),χ₈_nat_eq_if_mod_eight,ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have sign : J(A | S)*J(B | R) = -1 := by
    have h : χ₄ S * (J(A | S)*J(B | R))=χ₄ S * (-1) := calc
      _ = J(R | S)*J(S | R)*(J(A | S)*J(B | R)) := by rw [twist md cs or' os]
      _ = J(-2 | S)*J(2 | R) := by rw [j,k,removeSquare l us,removeSquare r vr]; ac_rfl
      _ = χ₄ S * (-1) := by
        rw [jacobiSym.neg _ hs,←two,jacobiSym.mul_right' 2 pr ps]
        ac_rfl
    rcases Nat.odd_mod_four_iff.mp os with t|t
    · rw [χ₄_nat_one_mod_four t,one_mul,one_mul] at h
      exact h
    rw [χ₄_nat_three_mod_four t,neg_mul,neg_mul,one_mul,one_mul] at h
    exact neg_injective h
  have oA := Nat.odd_iff.mpr (oddProduct (oddProduct (show (R*A*(u*u))%2=1 by rw [←l]; exact oa)).1).2
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega : (R*S)%4=1) oA,
    jacobiSym.mul_right' _ pr ps,Nat.cast_mul A,jacobiSym.mul_left,
    mul_mul_mul_comm,←pow_two,symbolSquare ca,one_mul,sign]

/-- Every coprime partition of the square class with Q ≡ 5 mod 8
    forces a quadratic nonresidue across the partition. -/
theorem cross {a Q T y : ℕ} (oa : a%2=1) (eq : a*(a+2)=Q*T*(y*y))
    (ct : Q.Coprime T) (md : Q%8=5) :
    (∃ p : ℕ, p.Prime ∧ p ∣ T ∧ J(Q | p) = -1) ∨
    (∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ J(T | q) = -1) := by
  have co : a.Coprime (a+2) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ⟨a/2,by omega⟩
  obtain ⟨R,S,A,B,u,v,h,k,l,r⟩ := splitProduct (by omega) co eq
  have sign : J(Q | A)*J(T | R) = -1 := by
    rw [h,k]
    exact partitionSign oa co (by rw [←h]; exact md) (by rw [←h,←k]; exact ct) l r
  have dvdA : A ∣ T := ⟨B,k⟩
  have dvdR : R ∣ Q := ⟨S,h⟩
  have cop : Int.gcd (Q:ℤ) A = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact ct.coprime_dvd_right dvdA
  rcases jacobiSym.eq_one_or_neg_one cop with ht|ht
  · rw [ht,one_mul] at sign
    obtain ⟨q,pq,dq,wq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one sign
    exact .inr ⟨q,pq,dvd_trans dq dvdR,wq⟩
  obtain ⟨p,pp,dp,wp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one ht
  exact .inl ⟨p,pp,dvd_trans dp dvdA,wp⟩

theorem pair {b Q T y : ℕ} {xs : List ℕ} (rep : Represents b 2 xs)
    (eq : value xs=Q*T*(y*y)) (ct : Q.Coprime T) (md : Q%8=5) :
    (∃ p : ℕ, p.Prime ∧ p ∣ T ∧ J(Q | p) = -1) ∨
    (∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ J(T | q) = -1) := by
  have ob := rep.2.1
  refine cross (a:=b+2) (y:=y) (by omega) ?_ ct md
  rw [←eq,←rep.2.2.2.2.2,block,block,block,Nat.mul_one,Nat.mul_comm]

theorem blockPair {b i d Q T y : ℕ} {xs : List ℕ} (rep : Represents b d xs)
    (_lo : 1 ≤ i) (_hi : i < d)
    (eq : (b+2*i)*(b+2*i+2)=Q*T*(y*y)) (ct : Q.Coprime T) (md : Q%8=5) :
    (∃ p : ℕ, p.Prime ∧ p ∣ T ∧ J(Q | p) = -1) ∨
    (∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ J(T | q) = -1) :=
  cross (by have := rep.2.1; omega) eq ct md


private theorem primeInNumerator {t q : ℕ} (pt : t%2=1) (co : t.Coprime q)
    (neg : J(t | q) = -1) : ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ J(p | q) = -1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases one : t=1
    · rw [one,Nat.cast_one,jacobiSym.one_left] at neg
      contradiction
    let p := t.minFac
    have pr : p.Prime := Nat.minFac_prime one
    have dv : p ∣ t := Nat.minFac_dvd t
    have cop : Int.gcd (p:ℤ) q = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact co.coprime_dvd_left dv
    rcases jacobiSym.eq_one_or_neg_one cop with hn|hn
    · obtain ⟨z,h⟩ := dv
      have lt : z<t := by
        have pz : 0<z := by by_contra b; rw [show z=0 by omega,Nat.mul_zero] at h; omega
        have tlt := Nat.mul_lt_mul_of_pos_right pr.one_lt pz
        rw [Nat.one_mul,←h] at tlt
        exact tlt
      have sub : z ∣ t := ⟨p,by rw [Nat.mul_comm]; exact h⟩
      have e : J(z | q) = -1 := by
        have eq : (t:ℤ)=(p:ℤ)*(z:ℤ) := by exact_mod_cast h
        rw [eq] at neg
        rw [jacobiSym.mul_left,hn,one_mul] at neg
        exact neg
      obtain ⟨r,prime,d,non⟩ := ih z lt (oddProduct (show (p*z)%2=1 by rw [←h]; exact pt)).2
        (co.coprime_dvd_left sub) e
      exact ⟨r,prime,dvd_trans d sub,non⟩
    exact ⟨p,pr,dv,hn⟩

/-- Even if the two groups change with the block, at least one
    prime of T is a quadratic nonresidue at a prime of Q. -/
theorem crossingPrimes {a Q T y : ℕ} (oa : a%2=1) (eq : a*(a+2)=Q*T*(y*y))
    (ct : Q.Coprime T) (md : Q%8=5) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ T ∧ q.Prime ∧ q ∣ Q ∧ J(p | q) = -1 := by
  have t : T%2=1 := (oddProduct (oddProduct (show Q*T*(y*y)%2=1 by
    rw [←eq,Nat.mul_mod,oa,show (a+2)%2=1 by omega])).1).2
  rcases cross oa eq ct md with ⟨p,pr,d,neg⟩ | ⟨q,qr,e,neg⟩
  · have op : Odd p := Nat.odd_iff.mpr (by
      obtain ⟨j,h⟩ := d
      rw [h] at t
      exact (oddProduct t).1)
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega : Q%4=1) op] at neg
    obtain ⟨q,qr,e,n⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one neg
    exact ⟨p,q,pr,d,qr,e,n⟩
  obtain ⟨p,pr,d,n⟩ := primeInNumerator t (ct.symm.coprime_dvd_right e) neg
  exact ⟨p,q,pr,d,qr,e,n⟩

theorem noSplitClass {a Q T y : ℕ} (oa : a%2=1) (ct : Q.Coprime T) (md : Q%8=5)
    (res : ∀ p : ℕ, p.Prime → p ∣ T → ∃ x : ℕ, (p : ℤ) ≡ (x : ℤ)^2 [ZMOD (Q : ℤ)]) :
    a*(a+2) ≠ Q*T*(y*y) := by
  intro h
  obtain ⟨p,q,pr,d,_,e,n⟩ := crossingPrimes oa h ct md
  obtain ⟨x,hx⟩ := res p pr d
  have m : (p:ℤ) ≡ (x:ℤ)^2 [ZMOD (q:ℤ)] :=
    Int.modEq_iff_dvd.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr e) (Int.modEq_iff_dvd.mp hx))
  rw [jacobiSym.mod_left' m,jacobiSym.pow_left] at n
  have s : 0 ≤ J(x | q)^2 := sq_nonneg _
  omega

private theorem collectSquares (r m s f : ℤ) :
    r*m*(f*(r*s))=r^2*(f*s*m) := by
  rw [pow_two,mul_left_comm f r s,mul_mul_mul_comm r m r (f*s),mul_comm m (f*s)]

/-- Tests with auxiliary moduli supported in the square part. The
    denominator may involve many primes and may grow with the product. -/
theorem probe {a Q D y : ℕ} (oa : a%2=1) (eq : a*(a+2)=D*(y*y))
    (sub : Q ∣ a*(a+2)) (coQ : D.Coprime Q) (md : Q%8=5 ∨ Q%8=7) :
    (∃ p : ℕ, p.Prime ∧ p ∣ D ∧ J(p | Q) = -1) ∨
    (∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ J(-(D:ℤ) | q) = -1) := by
  have co : a.Coprime (a+2) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ⟨a/2,by omega⟩
  obtain ⟨R,S,A,B,u,v,de,one,l,r⟩ := splitProduct (a:=a) (b:=a+2) (Q:=D) (T:=1)
    (y:=y) (by omega) co (by rw [Nat.mul_one]; exact eq)
  have a1 := Nat.dvd_one.mp (show A ∣ 1 from ⟨B,one⟩)
  have b1 := Nat.dvd_one.mp (show B ∣ 1 from ⟨A,by rw [Nat.mul_comm]; exact one⟩)
  rw [a1] at l
  rw [b1] at r
  obtain ⟨L,M,dl,dm,h⟩ := Nat.dvd_mul.mp sub
  have lQ : L ∣ Q := ⟨M,h.symm⟩
  have dR : R ∣ D := ⟨S,de⟩
  have du : u ∣ a := by rw [l]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right u u) _
  have dv : v ∣ a+2 := by rw [r]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right v v) _
  have um := (co.coprime_dvd_left du).coprime_dvd_right dm
  have vl := (co.symm.coprime_dvd_left dv).coprime_dvd_right dl
  have cq := coQ.coprime_dvd_left dR
  have sq := symbolSquare (cq.coprime_dvd_right lQ)
  have odd : Q%2=1 := by omega
  obtain ⟨lo,mo⟩ := oddProduct (a:=L) (b:=M) (by rw [h]; exact odd)
  have ol := Nat.odd_iff.mpr lo
  have pl : L≠0 := by omega
  have pm : M≠0 := by omega
  obtain ⟨j,k⟩ := opposite dl dm
  rw [removeSquare l um,Nat.cast_one,jacobiSym.one_left,mul_one] at j
  rw [removeSquare r vl,Nat.cast_one,jacobiSym.one_left,mul_one] at k
  have two : J(-2 | Q) = -1 := by
    rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr odd),χ₈'_nat_eq_if_mod_eight,
      ite_eq_right (by omega),ite_eq_right (by omega)]
  have sg : J(R | Q)*J(-(D:ℤ) | L) = -1 := by
    rw [←two,←h,jacobiSym.mul_right' _ pl pm,jacobiSym.mul_right' _ pl pm,
      jacobiSym.neg (D:ℤ) ol,jacobiSym.neg 2 ol,de,Nat.cast_mul,jacobiSym.mul_left,k,j]
    calc
      _ = J(R | L)^2 * (χ₄ L * J(S | L) * J(R | M)) := collectSquares _ _ _ _
      _ = _ := by rw [sq,one_mul]
  have g : Int.gcd (R:ℤ) Q = 1 := by rw [Int.gcd_natCast_natCast]; exact cq
  rcases jacobiSym.eq_one_or_neg_one g with pos|neg
  · rw [pos,one_mul] at sg
    obtain ⟨q,pr,d,t⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one sg
    exact .inr ⟨q,pr,dvd_trans d lQ,t⟩
  have or' : R%2=1 := (oddProduct (oddProduct
    (show R*1*(u*u)%2=1 by rw [←l]; exact oa)).1).1
  obtain ⟨p,pr,d,t⟩ := primeInNumerator or' cq neg
  exact .inl ⟨p,pr,dvd_trans d dR,t⟩

theorem headProbe {b m D y Q : ℕ} {xs : List ℕ} (rep : Represents b 2 (m::xs))
    (eq : value (m::xs)=D*(y*y)) (sub : Q ∣ df m) (coQ : D.Coprime Q)
    (md : Q%8=5 ∨ Q%8=7) :
    (∃ p : ℕ, p.Prime ∧ p ∣ D ∧ J(p | Q) = -1) ∨
    (∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ J(-(D:ℤ) | q) = -1) := by
  have ob := rep.2.1
  have t : (b+2)*(b+2+2)=value (m::xs) := by
    rw [←rep.2.2.2.2.2,block,block,block,Nat.mul_one,Nat.mul_comm]
  apply probe (by omega : (b+2)%2=1) (t.trans eq) _ coQ md
  rw [t]
  exact Nat.dvd_mul_right_of_dvd sub (value xs)

/-- A moving prime, with no restriction on the support of y. -/
theorem noThreeTimes {a P y : ℕ} (oa : a%2=1) (pr : P.Prime) (m : P%24=13) :
    a*(a+2) ≠ P*3*(y*y) := by
  intro eq
  have three : Nat.Prime 3 := by decide
  have co : P.Coprime 3 := (three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ P)).symm
  obtain ⟨p,q,hp,dp,hq,dq,n⟩ := crossingPrimes oa eq co (by omega)
  have ep := (Nat.prime_dvd_prime_iff_eq hp three).mp dp
  have eq' := (Nat.prime_dvd_prime_iff_eq hq pr).mp dq
  rw [ep,eq',jacobiSym.quadratic_reciprocity_one_mod_four'
    (Nat.odd_iff.mpr (by decide : 3%2=1)) (by omega : P%4=1)] at n
  have m3 : (P:ℤ) % (↑(3:ℕ):ℤ) = (1:ℤ) % (↑(3:ℕ):ℤ) := by omega
  rw [jacobiSym.mod_left' m3,jacobiSym.one_left] at n
  contradiction

end Classes
end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.Classes.cross
#print axioms DoubleFactorial.Odd.Classes.pair
#print axioms DoubleFactorial.Odd.Classes.blockPair
#print axioms DoubleFactorial.Odd.Classes.crossingPrimes
#print axioms DoubleFactorial.Odd.Classes.noSplitClass
#print axioms DoubleFactorial.Odd.Classes.probe
#print axioms DoubleFactorial.Odd.Classes.headProbe
#print axioms DoubleFactorial.Odd.Classes.noThreeTimes
