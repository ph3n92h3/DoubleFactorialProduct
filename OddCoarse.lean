import PairBound
import OddGrowth
import OddPrimitive

/-! Converting a distance-two height inequality into a uniform bound for
    arbitrary odd products. The integer proof does not use the finite cover. -/
namespace DoubleFactorial.Odd.Uniform
open Rank

/-- Combine estimates for groups of two or three, charging each prime
    larger than M to just one group. -/
theorem aggregate {b d M P A E K : Nat}
    (chunk : ∀ t l R, t%2=1 → 0<R → 2≤l → l≤3 →
      (∀ p, PrimeDivisor p → 1<p → p%2=1 → M<p → p ∣ block t l → p ∣ R) →
      block t l^E ≤ A^l*R^K)
    (odd : b%2=1) (pp : 0<P) (lo : 2≤d) (hi : d≤M)
    (big : ∀ p, PrimeDivisor p → 1<p → p%2=1 → M<p → p ∣ block b d → p ∣ P) :
    block b d^E ≤ A^d*P^K := by
  induction d using Nat.strongRecOn generalizing P with
  | ind d ih =>
    match d with
    | 0 | 1 => omega
    | d+2 =>
      let a := b+2*(d+1)
      let w := a*(a+2)
      let g := Nat.gcd P w
      have pg : 0<g := Nat.gcd_pos_of_pos_left _ pp
      have eq : block b (d+2)=w*block b d := by
        rw [block,block,← Nat.mul_assoc,Nat.mul_comm (b+2*(d+2))]
        rw [show b+2*(d+2)=a+2 by unfold a; omega]
      have pd : g ∣ P := Nat.gcd_dvd_left _ _
      have gd : g ∣ w := Nat.gcd_dvd_right _ _
      by_cases two : 2≤d
      · have ub : w^E≤A^2*g^K := by
          have eqw : block (b+2*d) 2=w := by
            simp only [block,Nat.mul_one]
            unfold w a
            rw [Nat.mul_comm (b+2*d+2*2),show b+2*d+2*1=b+2*(d+1) by omega,
              show b+2*d+2*2=b+2*(d+1)+2 by omega]
          rw [← eqw]
          apply chunk _ 2 g (by omega) pg (by decide) (by decide)
          intro q pr l o high dv
          rw [eqw] at dv
          exact Nat.dvd_gcd (big q pr l o high
            (by rw [eq]; exact Nat.dvd_mul_right_of_dvd dv _)) dv
        obtain ⟨s,f⟩ := pd
        have ps : 0<s := by
          by_cases z : s=0
          · rw [z,Nat.mul_zero] at f; omega
          omega
        have rest : block b d^E≤A^d*s^K := by
          apply ih d (by omega) ps two (by omega)
          intro q pr l o high dv
          have old := big q pr l o high (by rw [eq]; exact Nat.dvd_mul_left_of_dvd dv _)
          have co := ((Orders.two.2 q).resolve_left (by omega)).symm
          obtain ⟨j,u,v,h⟩ := findTerm pr l dv
          have miss : q.Coprime g := by
            apply (pr.2 g).resolve_left
            intro hit
            have pos : ∀ i, d<i → i≤d+2 → ¬q ∣ b+2*i := by
              intro i l' h' e
              have := Lucas.samePosition (d:=d+2) co u (by omega) (by omega)
                h' (by omega) h e
              omega
            have ca := (pr.2 a).resolve_left (pos (d+1) (by omega) (by omega))
            have z := ca.dvd_of_dvd_mul_left (Nat.dvd_trans hit gd)
            exact pos (d+2) (by omega) (by omega)
              (by rw [show b+2*(d+2)=a+2 by unfold a; omega]; exact z)
          rw [f] at old
          exact miss.dvd_of_dvd_mul_left old
        rw [eq,Nat.mul_pow w,f,Nat.mul_pow g,Nat.pow_add]
        apply Nat.le_trans (Nat.mul_le_mul ub rest)
        apply Nat.le_of_eq
        ac_rfl
      exact chunk b _ P odd pp lo (by omega) big

private theorem radicalProduct {b d M P Q : Nat} (height : PairBound)
    (odd : b%2=1) (pp : 0<P) (pq : 0<Q) (lo : 2≤d) (hi : d≤M)
    (small : ∀ p, PrimeDivisor p → 1<p → p≤M → p ∣ Q)
    (big : ∀ p, PrimeDivisor p → 1<p → p%2=1 → M<p → p ∣ block b d → p ∣ P) :
    block b d ≤ (2^128*Q^11)^d * P^22 := by
  have chunk : ∀ t l R, t%2=1 → 0<R → 2≤l → l≤3 →
      (∀ p, PrimeDivisor p → 1<p → p%2=1 → M<p → p ∣ block t l → p ∣ R) →
      block t l^1 ≤ (2^128*Q^11)^l*R^22 := by
    intro t l R ot pr ll hl hit
    let z := t+2*(l-1)
    let w := z*(z+2)
    have eq : block t l=w*block t (l-2) := by
      obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le ll
      unfold w z
      rw [h,Nat.add_comm 2 j,show j+2-1=j+1 by omega,show j+2-2=j by omega,
        block,block,← Nat.mul_assoc,Nat.mul_comm (t+2*(j+2))]
      rw [show t+2*(j+2)=t+2*(j+1)+2 by omega]
    have pair : w≤2^128*(Q*R)^11 := by
      apply height z _ (by unfold z; omega) (Nat.mul_pos pq pr)
      intro q qr h o dv
      by_cases low : q≤M
      · exact Nat.dvd_mul_right_of_dvd (small q qr h low) _
      exact Nat.dvd_mul_left_of_dvd (hit q qr h o (by omega)
        (by rw [eq]; exact Nat.dvd_mul_right_of_dvd dv _)) _
    have endBound : block t (l-2)≤w := by
      have tz : t+2≤z := by unfold z; omega
      apply Nat.le_trans _ (Nat.le_mul_of_pos_right z (by omega : 0<z+2))
      rcases (show l-2=0 ∨ l-2=1 by omega) with e|e
      · rw [e]; exact (by omega : 1≤z)
      rw [e,block,block,Nat.mul_one]; omega
    rw [Nat.pow_one,eq]
    apply Nat.le_trans (Nat.mul_le_mul_left _ endBound)
    rw [← Nat.pow_two]
    rw [Nat.mul_pow,← Nat.mul_assoc] at pair
    apply Nat.le_trans (Nat.pow_le_pow_left pair 2)
    rw [Nat.mul_pow,← Nat.pow_mul R]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos pq)) ll)
  simpa using aggregate chunk odd pp lo hi big

private theorem binaryCap {b d m : Nat} {xs : List Nat} (height : PairBound)
    (rep : Represents b d (m::xs)) :
    value (m::xs) ≤ 2^(128*d+22*(d*d)+44*m) := by
  obtain ⟨P,pp,hp,hP⟩ := primeCover m
  obtain ⟨Q,pq,hq,hQ⟩ := primeCover d
  obtain ⟨z,o,_,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨z,o,Nat.le_refl _,t⟩
  have h := radicalProduct (b:=b) (d:=d) (P:=P) height rep.2.1 pp pq rep.2.2.1
    (Nat.le_refl _) hQ (fun p pr l odd _ dv => hP p pr l
      (primeCap pr l odd ch (by rw [← rep.2.2.2.2.2]; exact dv)))
  rw [rep.2.2.2.2.2] at h
  apply Nat.le_trans h
  rw [show 4=2^2 by decide] at hp hq
  apply Nat.le_trans (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 11)) d)
    (Nat.pow_le_pow_left hp 22))
  simp only [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  grind

private theorem tailBits {a m : Nat} {xs : List Nat} (big : 16*3^(2*a)≤m) :
    2^(3*(a*((15*m+31)/32))) ≤ value (m::xs) := by
  let k := (15*m+31)/32
  have small := tailLower (m:=m) (a:=2*a) (k:=k) (by unfold k; omega)
  have lo : df m≤value (m::xs) := Nat.le_mul_of_pos_right _ (positive xs)
  apply Nat.le_trans _ (Nat.le_trans small lo)
  rw [Nat.mul_assoc,Nat.pow_mul,Nat.pow_mul 3]
  exact Nat.pow_le_pow_left (by decide) _

/-- The upstream distance-two inequality alone suffices for uniform
    finiteness. This scale does not suffice for the sharper finite cover. -/
theorem coarseBound {b d m : Nat} {xs : List Nat} (height : PairBound)
    (rep : Represents b d (m::xs)) : m<16*3^64 := by
  apply Nat.lt_of_not_ge
  intro big
  let L := m.log2+1
  have pl : 25≤L := by
    have := (Nat.le_log2 (by omega : m≠0)).mpr (show 2^24≤m by omega)
    unfold L; omega
  have fit : 2048*L*L≤m := Nat.le_trans
    (Mass.polynomial (a:=2048) (by decide : 3≤25) (by decide) pl)
    (Nat.log2_self_le (by omega))
  have len : d≤8*L := (shortBlock rep (Nat.le_trans (by decide) big)).2
  have sq := Nat.mul_le_mul len len
  rw [Nat.mul_mul_mul_comm] at sq
  rw [Nat.mul_assoc] at fit
  have low := tailBits (a:=32) (xs:=xs) (m:=m) big
  have z := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans low (binaryCap height rep))
  have := Nat.mul_le_mul_left L pl
  omega

theorem coarsePair {b m : Nat} {xs : List Nat} (height : PairBound)
    (rep : Represents b 2 (m::xs)) : m<16*3^32 := by
  apply Nat.lt_of_not_ge
  intro big
  obtain ⟨P,pp,hp,hP⟩ := primeCover m
  obtain ⟨z,o,_,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨z,o,Nat.le_refl _,t⟩
  have eq : (b+2)*(b+2+2)=value (m::xs) := by have := pairSquare rep; grind
  have ub := height (b+2) P (by have := rep.2.1; omega) pp (fun p pr l odd dv =>
    hP p pr l (primeCap pr l odd ch (by rw [← eq]; exact dv)))
  rw [eq] at ub
  have le := Nat.le_trans (tailBits (a:=16) (m:=m) (xs:=xs) big)
    (Nat.le_trans ub (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 11)))
  rw [show 4=2^2 by decide,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at le
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le
  omega

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.coarseBound
#print axioms DoubleFactorial.Odd.Uniform.coarsePair
