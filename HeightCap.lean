import DistanceBound
import PrimeSharp
import HeightTwice
import OddCoarse
import CoverLogs

namespace DoubleFactorial.Odd
open Uniform
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

set_option maxHeartbeats 800000 in
private theorem groupCost (height : DistanceHeight) {t l R : Nat}
    (ot : t%2=1) (pr : 0<R) (ll : 2≤l) (hl : l≤3)
    (sub : ∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ block t l → p ∣ R) :
    block t l^50 ≤ 2^6400*R^229 := by
  rcases (show l=2 ∨ l=3 by omega) with h|h
  · subst l
    have eq : block t 2=(t+2)*(t+4) := by
      simp only [block,Nat.mul_one]
      exact Nat.mul_comm ..
    have bd := height 2 (t+2) (t+4) R (.inl rfl) (by omega) rfl pr (by rwa [← eq])
    have le : block t 2≤(t+4)^2 := by
      rw [eq,Nat.pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans (Nat.pow_le_pow_left le 50) (by rw [← Nat.pow_mul,show 2*50=100 by decide]; exact bd)
  subst l
  let B := (t+2)*(t+6)
  let C := (t+4)^2
  have eq : block t 3=B*(t+4) := by
    simp only [block,Nat.mul_one]
    change (t+6)*((t+4)*(t+2))=_; unfold B; ac_rfl
  have ord : B%2=1 := by
    unfold B; rw [Nat.mul_mod,show (t+2)%2=1 by omega,show (t+6)%2=1 by omega]
  have diff : C=B+4 := by unfold B C; grind
  have bd : C^100≤2^6400*R^229 := by
    apply height 4 B C R (.inr rfl) ord diff pr
    intro p hp h o dv
    rw [eq] at sub
    apply sub p hp h o
    rcases hp.2 B with l|co
    · exact Nat.dvd_mul_right_of_dvd l _
    have z := co.dvd_of_dvd_mul_left dv
    unfold C at z
    rw [Nat.pow_two] at z
    exact Nat.dvd_mul_left_of_dvd ((hp.2 (t+4)).elim id
      (fun c => c.dvd_of_dvd_mul_left z)) _
  have le : block t 3≤C^2 := by
    rw [eq,Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by unfold C; rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
  exact Nat.le_trans (Nat.pow_le_pow_left le 50) (by rw [← Nat.pow_mul,show 2*50=100 by decide]; exact bd)

private theorem heightUpper {b m d : Nat} {xs : List Nat} (height : DistanceHeight)
    (rep : Represents b d (m::xs)) (large : 100000≤m) :
    value (m::xs)^50≤2^(3200*d+458*(d*d)+229*(1613*m/1000)) := by
  obtain ⟨P,pp,hp,hP⟩ := Primorial.largeCover m large
  obtain ⟨Q,pq,hq,hQ⟩ := primeCover d
  obtain ⟨z,o,_,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨z,o,Nat.le_refl _,t⟩
  let A := 2^3200*Q^229
  have chunk : ∀ t l R, t%2=1 → 0<R → 2≤l → l≤3 →
      (∀ p, PrimeDivisor p → 1<p → p%2=1 → d<p → p ∣ block t l → p ∣ R) →
      block t l^50 ≤ A^l*R^229 := by
    intro t l R ot pr ll hl inc
    have h : block t l^50 ≤ 2^6400*(Q*R)^229 := by
      apply groupCost height ot (Nat.mul_pos pq pr) ll hl
      intro p prime l o hit
      by_cases small : p≤d
      · exact Nat.dvd_mul_right_of_dvd (hQ p prime l small) _
      exact Nat.dvd_mul_left_of_dvd (inc p prime l o (by omega) hit) _
    rw [Nat.mul_pow,← Nat.mul_assoc] at h
    apply Nat.le_trans h
    apply Nat.mul_le_mul_right
    apply Nat.le_trans _ (Nat.pow_le_pow_right
      (show 0<A from Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos pq)) ll)
    unfold A
    rw [Nat.mul_pow,← Nat.pow_mul,Nat.pow_two (Q^229)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos pq))
  have h := aggregate chunk rep.2.1 pp rep.2.2.1 (Nat.le_refl _) (fun p pr l odd _ dv =>
    hP p pr l (primeCap pr l odd ch (by rw [← rep.2.2.2.2.2]; exact dv)))
  rw [rep.2.2.2.2.2] at h
  apply Nat.le_trans h
  rw [show 4=2^2 by decide] at hq
  apply Nat.le_trans (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 229)) d)
    (Nat.pow_le_pow_left hp 229))
  simp only [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  grind

private theorem lowerTrans {e f x : Nat} (ef : e≤f) (h : 2^f≤x) : 2^e≤x :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) ef) h

private theorem anchor {i : Nat} (hi : i≤49999) (b : 1938*(2*i+1)≤Cover.S i-i) :
    2^(1938*(2*i+1)) ≤ df (2*i+1)^256 := lowerTrans b (Cover.digits i hi).2.1

private theorem heightLower {m : Nat} (o : m%2=1) (large : 99999≤m) :
    2^(1938*m)≤df m^256 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases base : m=99999
    · subst m
      have cert : 1938*(2*49999+1)≤Cover.S 49999-49999 := by decide +kernel
      rw [← show 2*49999+1=99999 by decide]
      generalize h : 49999=i at cert ⊢
      exact anchor (by omega) cert
    obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
    have h := ih j (by omega) (by omega) (by omega)
    have t := Nat.pow_le_pow_left (by omega : 2^16≤j+2) 256
    rw [← Nat.pow_mul] at t
    rw [df,Nat.mul_pow,Nat.mul_add,Nat.add_comm (1938*j),Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) t) h

/-- The support cutoff follows from the rough two-distance estimate.
    The proof needs no separate prime number theorem or Dusart bound. -/
theorem indexOfDistance (height : DistanceHeight) {b m d : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) : m<100000 := by
  apply Nat.lt_of_not_ge
  intro large
  have len := twiceLog rep (by omega)
  have sq : 80*(d*d)≤m := by
    by_cases low : m.log2+1≤17
    · have t := Nat.mul_le_mul (by omega : d≤34) (by omega : d≤34)
      omega
    have p := Mass.polynomial (a:=320) (by decide : 3≤18) (by decide)
      (show 18≤m.log2+1 by omega)
    have h := Nat.le_trans p (Nat.log2_self_le (n:=m) (by omega))
    rw [Nat.mul_assoc] at h
    have t := Nat.mul_le_mul len len
    rw [Nat.mul_mul_mul_comm] at t
    omega
  have ld : 2500*d≤m := by
    by_cases low : d≤32
    · omega
    have := Nat.mul_le_mul_left d (show 32≤d by omega)
    omega
  have lower := heightLower rep.2.2.2.2.1.2.1 (by omega)
  have sub : df m≤value (m::xs) := Nat.le_mul_of_pos_right _ (positive xs)
  have a := Nat.pow_le_pow_left (Nat.le_trans lower (Nat.pow_le_pow_left sub 256)) 50
  rw [Nat.pow_right_comm (value (m::xs))] at a
  have e := Nat.le_trans a (Nat.pow_le_pow_left (heightUpper height rep large) 256)
  rw [← Nat.pow_mul,← Nat.pow_mul] at e
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
  omega

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.indexOfDistance
