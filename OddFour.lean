import OddPell
import OddCharacters

/-! Products supported on the first four odd primes. -/
namespace DoubleFactorial.Odd
open Orders

theorem eleven : PrimeDivisor 11 := by
  apply byFactors (by decide)
  intro u v h hu hv
  have a : u ≠ 2 := by intro t; rw [t] at h; omega
  have b : v ≠ 2 := by intro t; rw [t] at h; omega
  have s := Nat.mul_le_mul_left u (show 3 ≤ v by omega)
  have t := Nat.mul_le_mul_right v (show 3 ≤ u by omega)
  rw [show u=3 by omega,show v=3 by omega] at h
  contradiction

namespace Four

def Shape (w : Nat) : Prop :=
  ∃ x y z t : Nat, z+2*t ≤ x ∧ z ≤ y ∧ t ≤ z ∧ w=3^x*5^y*7^z*11^t

private theorem below {b : Nat} {xs : List Nat} (ch : chain b xs)
    (miss : ¬11 ∣ value xs) : Shape (value xs) := by
  by_cases has : 7 ∣ value xs
  · obtain ⟨x,y,z,_,hx,hy,e⟩ := sevenPowers ch miss has
    exact ⟨x,y,z,0,hx,hy,Nat.zero_le _,by rw [Nat.pow_zero,Nat.mul_one,e]⟩
  obtain ⟨z,r,n,e,d⟩ := stripSeven ch miss
  cases z with
  | succ z =>
    rw [e,Nat.pow_succ] at has
    exact False.elim (has (Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_left_of_dvd (by decide : 7 ∣ 105) _) _))
  | zero =>
    change r ∣ (3*5)^n at d
    rw [Nat.mul_pow] at d
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp d
    obtain ⟨x,rfl⟩ := divisorOfPower three ha
    obtain ⟨y,rfl⟩ := divisorOfPower five hb
    exact ⟨x,y,0,0,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,by simpa using e⟩

theorem shape {b : Nat} {xs : List Nat} (ch : chain b xs)
    (miss : ¬13 ∣ value xs) : Shape (value xs) := by
  induction xs generalizing b with
  | nil => exact ⟨0,0,0,0,by decide,by decide,by decide,rfl⟩
  | cons u us ih =>
    by_cases d : 11 ∣ value (u::us)
    · obtain ⟨hu,pu,_,tail⟩ := ch
      have own : chain u (u::us) := ⟨hu,pu,Nat.le_refl _,tail⟩
      have lo := (forced own (by decide : 9%2=1) (by decide +kernel) (by decide) d).1
      change ¬ 13 ∣ df u * value us at miss
      have hi : u < 13 := Nat.lt_of_not_ge fun g =>
        miss (Nat.dvd_mul_right_of_dvd (element (by decide) pu g) _)
      obtain ⟨x,y,z,t,hx,hy,hz,e⟩ := ih tail (fun f => miss (Nat.dvd_mul_left_of_dvd f _))
      refine ⟨x+3,y+1,z+1,t+1,by omega,by omega,by omega,?_⟩
      change df u * value us = _
      rw [show u=11 by omega,show df 11=3^3*5*7*11 by decide +kernel,e,Nat.pow_add,
        Nat.pow_succ 5,Nat.pow_succ 7,Nat.pow_succ 11]
      ac_rfl
    · exact below ch d

private theorem outgrow {x y z t : Nat} (hx : z+2*t ≤ x) (hy : z ≤ y)
    (hz : t ≤ z) (pos : 1≤t) : 7^z*11^t+2 < 3^x*5^y := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 3>0) hx)
    (Nat.pow_le_pow_right (by decide : 5>0) hy)
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_right_comm,← Nat.mul_pow] at h
  let k := z-t
  have e : z=k+t := by unfold k; omega
  rw [e,Nat.pow_add,Nat.mul_assoc,← Nat.mul_pow] at h
  rw [e,Nat.pow_add,Nat.mul_assoc,← Nat.mul_pow]
  have w : 77^t+2 < 135^t := by
    cases t with
    | zero => omega
    | succ t =>
      have g := Nat.pow_le_pow_left (by decide : 77 ≤ 135) t
      have j := Nat.pow_pos (n:=t) (by decide : 0<77)
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
  have a := Nat.mul_lt_mul_of_pos_left w (Nat.pow_pos (n:=k) (by decide : 0<7))
  rw [Nat.mul_add] at a
  have l := Nat.mul_le_mul_right (135^t) (Nat.pow_le_pow_left (by decide : 7 ≤ 15) k)
  have p := Nat.pow_pos (n:=k) (by decide : 0<7)
  change 15^k*135^t ≤ _ at h
  change 7^k*77^t+2 < _
  omega

private theorem sq {p x : Nat} (h : ¬2 ∣ x) : ∃ r, p^x=p*(r*r) := by
  refine ⟨p^(x/2),?_⟩
  rw [← Nat.pow_add,← Nat.pow_succ',show (x/2+x/2).succ=x by omega]

private theorem sqProduct {x y z t : Nat}
    (h : ¬2 ∣ x ∧ ¬2 ∣ y ∧ ¬2 ∣ z ∧ ¬2 ∣ t) :
    ∃ r, 3^x*5^y*7^z*11^t=1155*(r*r) := by
  obtain ⟨i,hi⟩ := sq (p:=3) h.1
  obtain ⟨j,hj⟩ := sq (p:=5) h.2.1
  obtain ⟨k,hk⟩ := sq (p:=7) h.2.2.1
  obtain ⟨l,hl⟩ := sq (p:=11) h.2.2.2
  refine ⟨i*j*k*l,?_⟩
  rw [hi,hj,hk,hl,show 1155=3*5*7*11 by decide]
  ac_rfl

private theorem mustShare {a p i : Nat} (ha : 1<a) (na : ¬PrimePower a)
    (hp : PrimeDivisor p) (big : 1<p) (d : a ∣ p^i) : False := by
  obtain ⟨k,e⟩ := divisorOfPower hp d
  have l : 1 ≤ k := by
    cases k with
    | zero => rw [Nat.pow_zero] at e; omega
    | succ k => omega
  exact na ⟨p,k,big,hp,l,e⟩

private theorem away {a b p : Nat} (diff : a=b+2 ∨ b=a+2) (hp : PrimeDivisor p)
    (big : 2<p) (d : p ∣ a) (i : Nat) : b.Coprime (p^i) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (hp.2 b).resolve_left
  intro db
  have t : p ∣ 2 := by
    rcases diff with h|h
    · rw [h] at d; exact (Nat.dvd_add_right db).mp d
    · rw [h] at db; exact (Nat.dvd_add_right d).mp db
  exact Nat.not_dvd_of_pos_of_lt (by decide) big t

private theorem assign {a b x y z t p q r : Nat} (diff : a=b+2 ∨ b=a+2)
    (hb : 1<b) (nb : ¬PrimePower b)
    (hp : PrimeDivisor p) (hq : PrimeDivisor q) (hr : PrimeDivisor r)
    (P : 2<p) (Q : 2<q) (R : 2<r) (d3 : 3 ∣ a) (dp : p ∣ a)
    (eqn : a*b=3^x*p^y*q^z*r^t) :
    a=3^x*p^y ∧ b=q^z*r^t ∧ q ∣ b ∧ r ∣ b := by
  rw [Nat.mul_assoc _ (q^z)] at eqn
  have cp := (away diff three (by decide) d3 x).mul_right (away diff hp P dp y)
  have f := cp.dvd_of_dvd_mul_left (show b ∣ 3^x*p^y*(q^z*r^t) from ⟨a,by rw [← eqn,Nat.mul_comm]⟩)
  have dq : q ∣ b := (hq.2 b).resolve_right fun c =>
    mustShare hb nb hr (by omega) ((c.symm.pow_right _).dvd_of_dvd_mul_left f)
  have dr : r ∣ b := (hr.2 b).resolve_right fun c =>
    mustShare hb nb hq (by omega) ((c.symm.pow_right _).dvd_of_dvd_mul_right f)
  have co := (away diff.symm hq Q dq z).mul_right (away diff.symm hr R dr t)
  have u := co.symm.dvd_of_dvd_mul_left (show q^z*r^t ∣ a*b by rw [eqn]; exact Nat.dvd_mul_left _ _)
  have be := Nat.dvd_antisymm f u
  rw [← be] at eqn
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) eqn,be,dq,dr⟩

private theorem split {a b x y z t : Nat} (ha : 1<a) (hb : 1<b)
    (na : ¬PrimePower a) (nb : ¬PrimePower b)
    (diff : a=b+2 ∨ b=a+2) (d3 : 3 ∣ a)
    (hx : z+2*t≤x) (hy : z≤y) (hz : t≤z)
    (eqn : a*b=3^x*5^y*7^z*11^t) :
    ∃ r, 3^x*5^y*7^z*11^t=1155*(r*r) := by
  rcases five.2 a with d5|c5
  · obtain ⟨ea,eb,_,d11⟩ := assign diff hb nb five seven eleven (by decide) (by decide)
      (by decide) d3 d5 eqn
    have pos : 1≤t := by
      cases t with
      | zero =>
        rw [Nat.pow_zero,Nat.mul_one] at eb
        rw [eb] at d11
        have := ((by decide : Nat.Coprime 11 7).pow_right z).eq_one_of_dvd d11
        contradiction
      | succ t => omega
    have g := outgrow hx hy hz pos
    omega
  rcases seven.2 a with d7|c7
  · have eq : a*b=3^x*7^z*5^y*11^t := by rw [eqn]; ac_rfl
    obtain ⟨ea,eb,d5,_⟩ := assign diff hb nb seven five eleven (by decide) (by decide)
      (by decide) d3 d7 eq
    exact False.elim (Characters.noCross ea eb d3 d7 d5 diff)
  rcases eleven.2 a with d11|c11
  · have eq : a*b=3^x*11^t*5^y*7^z := by rw [eqn]; ac_rfl
    obtain ⟨ea,eb,d5,d7⟩ := assign diff hb nb eleven five seven (by decide) (by decide)
      (by decide) d3 d11 eq
    exact sqProduct (Characters.oddCross ea eb d3 d11 d5 d7 diff)
  have h : a ∣ 3^x*5^y*7^z*11^t := ⟨b,eqn.symm⟩
  have f := (c11.symm.pow_right _).dvd_of_dvd_mul_right h
  have g := (c7.symm.pow_right _).dvd_of_dvd_mul_right f
  exact False.elim (mustShare ha na three (by decide)
    ((c5.symm.pow_right _).dvd_of_dvd_mul_right g))

theorem pair {b : Nat} {xs : List Nat} (rep : Represents b 2 xs)
    (dv : df 11 ∣ value xs) (miss : ¬13 ∣ value xs) : False := by
  have notPure : ¬(PrimePower (b+2) ∨ PrimePower (b+4)) := by
    intro pure
    obtain ⟨rfl,rfl⟩ := (classifyPrimePowerPair pure).mp rep
    exact (by decide +kernel : ¬df 11 ∣ value [5,5,3]) dv
  obtain ⟨x,y,z,t,hx,hy,hz,e⟩ := shape rep.2.2.2.2.1 miss
  have eqn := rep.2.2.2.2.2
  change (b+4)*((b+2)*1)=value xs at eqn
  rw [Nat.mul_one] at eqn
  have d := Nat.dvd_trans (by decide +kernel : 3 ∣ df 11) dv
  rw [← eqn] at d
  rw [e] at eqn
  suffices ∃ r, 3^x*5^y*7^z*11^t=1155*(r*r) by
    obtain ⟨r,h⟩ := this
    exact noSquare1155 rep dv (e.trans h)
  rcases three.2 (b+4) with d3|c3
  · exact split (by omega) (by omega) (fun p => notPure (.inr p)) (fun p => notPure (.inl p))
      (Or.inl rfl) d3 hx hy hz eqn
  rw [Nat.mul_comm] at eqn
  exact split (by omega) (by omega) (fun p => notPure (.inl p)) (fun p => notPure (.inr p))
    (Or.inr rfl) (c3.dvd_of_dvd_mul_left d) hx hy hz eqn

end Four
end DoubleFactorial.Odd
