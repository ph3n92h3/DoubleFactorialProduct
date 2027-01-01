import CertifiedSolutions

namespace DoubleFactorial.Odd
open Rank Uniform Price

/-- The sharp estimate at the actual support, without logarithms or tables
    in its hypotheses. Only pairs require lower bounds on the orders. -/
def PricedHeight : Prop :=
  ∀ (pair : Bool) (m B C : Nat), 7≤m → m<100000 → B%2=1 →
    C=B+(if pair then 2 else 4) →
    (∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ B*C →
      p≤m ∧ (pair=true → p^((m/p+1)/2) ∣ B*C)) →
    C.log2 ≤ upper (cost pair m m)

private theorem endLog {t : Nat} (ht : 2≤t) :
    (t+2).log2 ≤ (t^2).log2 / 2 + 1 := by
  have low := Nat.log2_self_le (n:=t+2) (by omega)
  have z : 2^((t+2).log2-1) ≤ t := by
    by_cases h : (t+2).log2=0
    · rw [h]; change 1≤t; omega
    rw [show (t+2).log2=((t+2).log2-1)+1 by omega, Nat.pow_succ] at low
    omega
  have sq := Nat.pow_le_pow_left z 2
  rw [← Nat.pow_mul] at sq
  have := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by omega : 0<t)))).mpr sq
  omega

private theorem tripleDiv {t b j p : Nat} (pr : PrimeDivisor p)
    (a : t=b+2*j+2) (dv : p ∣ (t*(t+4))*(t+2)^2) : p ∣ block b (j+3) := by
  have eq : block b (j+3)=(t+4)*((t+2)*(t*block b j)) := by
    rw [block,block,block,show b+2*(j+3)=t+4 by omega,show b+2*(j+2)=t+2 by omega,
      show b+2*(j+1)=t by omega]
  rw [eq]
  rcases pr.2 (t*(t+4)) with hit|miss
  · rcases pr.2 t with l|r
    · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd l _) _) _
    exact Nat.dvd_mul_right_of_dvd (r.dvd_of_dvd_mul_left hit) _
  have s := miss.dvd_of_dvd_mul_left dv
  rw [Nat.pow_two] at s
  have h := (pr.2 (t+2)).elim id (fun v => v.dvd_of_dvd_mul_left s)
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _

theorem endpointOfPrice (price : PricedHeight) : EndpointEstimate := by
  intro b d m xs rep lg lo sm
  apply endpointsOfPrice lo sm
  obtain ⟨_,o,hd,_,ch,eq⟩ := rep
  obtain ⟨lm,om,_,rest⟩ := ch
  have c : chain m (m::xs) := ⟨lm,om,Nat.le_refl _,rest⟩
  by_cases pair : d=2
  · subst d
    change (b+4).log2≤upper (cost true m m)
    apply price true m (b+2) (b+4) lo sm (by omega) rfl
    intro p pr hp op hit
    have w : (b+2)*(b+4)=value (m::xs) := by
      rw [←eq,block,block,block,Nat.mul_one,Nat.mul_comm]
    rw [w] at hit ⊢
    refine ⟨primeCap pr hp op c hit,fun _ => ?_⟩
    apply ((valueExact pr op hp c).iff hp).mpr
    rw [total,recEq hp]
    unfold half; omega
  obtain ⟨j,rfl⟩ : ∃ j, d=j+3 := ⟨d-3,by omega⟩
  let t := b+2*j+2
  have ot : t%2=1 := by unfold t; omega
  have odd : t*(t+4)%2=1 := by rw [Nat.mul_mod,ot,show (t+4)%2=1 by omega]
  have diff : (t+2)^2=t*(t+4)+4 := by grind
  have bd : ((t+2)^2).log2 ≤ upper (cost false m m) := by
    apply price false m (t*(t+4)) _ lo sm odd diff
    intro p pr hp op dv
    exact ⟨primeCap pr hp op c (by rw [←eq]; exact tripleDiv pr rfl dv),by simp⟩
  rw [decide_eq_false pair,show b+2*(j+3)=t+2+2 by unfold t; omega]
  change _≤upper (cost false m m)/2+1
  have := endLog (t:=t+2) (by omega)
  omega

theorem estimateOfPrices (height : DistanceHeight) (price : PricedHeight) :
    AnalyticEstimate := estimateOfDistance height (endpointOfPrice price)

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.estimateOfPrices
