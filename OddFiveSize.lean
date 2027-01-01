import OddFiveBlock
import OddRadical

/-! A uniform size reduction using only the final pair. -/
namespace DoubleFactorial.Odd.Five
open Rank Uniform

variable {b d m : Nat} {xs : List Nat}

theorem endpoint {c H : Nat} (hc : 4≤c) (h : 2≤H)
    (small : (c-2)*c<2^(2*H-1)) : c<2^H := by
  have z := below (b:=c-4) h (by
    rw [show c-4+2=c-2 by omega,show c-4+4=c by omega]; exact small)
  omega

set_option exponentiation.threshold 1024 in
theorem ceiling (est : Estimate) (rep : Represents b d (m::xs))
    (deep : Deep (value (m::xs))) {S K : Nat} (ps : 0<S) (sk : S≤2^K)
    (small : ∀ p, PrimeDivisor p → 1<p → p%2=1 → p<d → p ∣ S) :
    b+2*d<2^(290+23*K) := by
  apply endpoint (by have := rep.2.2.1; omega) (by omega)
  apply Nat.lt_of_lt_of_le (tail est rep deep ps small).1
  have t := Nat.mul_le_mul_left (2^578) (Nat.pow_le_pow_left sk 46)
  rw [← Nat.pow_mul,← Nat.pow_add] at t
  exact Nat.le_trans t (Nat.pow_le_pow_right (by decide) (by omega))

theorem indexCap (est : Estimate) (rep : Represents b d (m::xs))
    (deep : Deep (value (m::xs))) : m<65536 := by
  apply Nat.lt_of_not_ge
  intro large
  obtain ⟨S,ps,sk,cover⟩ := primeCover d
  rw [show 4=2^2 by decide,← Nat.pow_mul] at sk
  have h := ceiling est rep deep ps sk (fun p pr l _ t => cover p pr l (by omega))
  have lt : (b+2*d).log2<290+23*(2*d) :=
    Nat.lt_of_not_ge (fun g => Nat.not_le_of_lt h ((Nat.le_log2 (by have := rep.1; omega)).mp g))
  have v := logOrder rep (((valueExact Orders.three (by decide) (by decide) (headChain rep)).iff
    (by decide)).mpr (Nat.le_refl _))
  have a := Mass.index (headChain rep).2.1
  rw [total] at v
  have t := (shortBlock rep large).2
  have low : 16≤m.log2 := (Nat.le_log2 (by omega)).mpr large
  have poly (n : Nat) (l : 16≤n) : 2000*(n+2)≤2^n := by
    obtain ⟨j,rfl⟩ : ∃ j, n=16+j := ⟨n-16,by omega⟩
    induction j with
    | zero => decide
    | succ j ih =>
      rw [← Nat.add_assoc, Nat.pow_succ]
      have := ih (by omega)
      omega
  have := Nat.le_trans (poly _ low) (Nat.log2_self_le (by omega))
  omega

private theorem localSlope {u a L : Nat} (o : u%2=1)
    (size : u≤2^L) (la : 11*L≤5*a) (pa : 18≤a) : df u ≤ 2^(a*ord 3 u) := by
  by_cases tiny : u<64
  · have l := Mass.index o
    apply Nat.le_trans (Mass.single o)
    apply Nat.le_trans (Nat.pow_le_pow_left (by omega : u≤2^6) _)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (by omega : 6*((u-1)/2)≤18*ord 3 u) (Nat.mul_le_mul_right _ pa))
  have g : 5*((u-1)/2)≤11*ord 3 u := by
    rw [recEq (by decide : 1<3) u,recEq (by decide : 1<3) (u/3),
      recEq (by decide : 1<3) (u/3/3)]
    have ly (x : Nat) (hx : x%2=1) : x ≤ 6*half (x/3)+1 := by unfold half; omega
    have ly2 : u ≤ 18*half (u/3/3)+7 := by rw [Nat.div_div_eq_div_mul]; unfold half; omega
    have ly3 : u ≤ 54*half (u/3/3/3)+25 := by
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]; unfold half; omega
    have := ly u o
    omega
  apply Nat.le_trans (Mass.single o)
  apply Nat.le_trans (Nat.pow_le_pow_left size _)
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have k := Nat.mul_le_mul_left L g
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm L 5,Nat.mul_comm L 11,Nat.mul_assoc 5] at k
  have j := Nat.mul_le_mul_right (ord 3 u) la
  rw [Nat.mul_assoc 5] at j
  omega

def Slope (a m : Nat) := ∀ u, u%2=1 → u≤m → df u≤2^(a*ord 3 u)

theorem slope {m a L : Nat} (size : m≤2^L) (la : 11*L≤5*a) (pa : 18≤a) : Slope a m :=
  fun _ o l => localSlope o (Nat.le_trans l size) la pa

theorem mass {a : Nat} (s : Slope a m) (ch : chain m xs) :
    value xs≤2^(a*total 3 xs) := by
  induction xs generalizing m with
  | nil => simp [value,total]
  | cons u us ih =>
    obtain ⟨_,o,l,t⟩ := ch
    rw [total,Nat.mul_add,Nat.pow_add]
    exact Nat.mul_le_mul (s u o l) (ih (fun v ov h => s v ov (Nat.le_trans h l)) t)

theorem sandwich (rep : Represents b d (m::xs)) {a : Nat}
    (s : Slope a m) (big : 2≤(b+2*d).log2) :
    ((b+2*d).log2-2)*d≤a*total 3 (m::xs) ∧
    6*total 3 (m::xs)<4*((b+2*d).log2+1)+3*d := by
  have x := Nat.le_trans (logLowerFrom rep big) (mass s (headChain rep))
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp x,
    logOrder rep (((valueExact Orders.three (by decide) (by decide) (headChain rep)).iff
      (by decide)).mpr (Nat.le_refl _))⟩

theorem length {a t D : Nat} (rep : Represents b d (m::xs))
    (s : Slope a m) (lo : t≤(b+2*d).log2) (h : 2≤t)
    (one : 3*a≤6*(t-2)) (two : 4*a≤6*D)
    (ok : a*(4*(t+1)+3*D)≤6*(t-2)*D) (pos : 0<a) : d<D := by
  obtain ⟨x,y⟩ := sandwich rep s (by omega)
  apply Nat.lt_of_not_ge
  intro le
  let u := (b+2*d).log2
  have strict := Nat.mul_lt_mul_of_pos_left y pos
  rw [Nat.mul_left_comm a 6] at strict
  have bad := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 6 x) strict
  change 6*((u-2)*d)<a*(4*(u+1)+3*d) at bad
  have k := Nat.mul_le_mul_right (d-D) one
  have v := Nat.mul_le_mul_right (u-t) (show 4*a≤6*d by omega)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_right_comm 6 d u,Nat.mul_right_comm 6 d t] at v
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub 6 t 2,Nat.sub_mul,Nat.sub_mul] at k
  rw [Nat.mul_add a,← Nat.mul_assoc a 4,← Nat.mul_assoc a 3,Nat.mul_comm a 4,
    Nat.mul_comm a 3,Nat.mul_add (4*a),Nat.mul_one] at bad ok
  rw [← Nat.mul_assoc,Nat.mul_sub 6 u 2,Nat.sub_mul] at bad
  rw [Nat.mul_sub 6 t 2,Nat.sub_mul] at ok
  have tu : t≤u := lo
  have mono := Nat.mul_le_mul_left (3*a) le
  have monot := Nat.mul_le_mul_left (4*a) tu
  have b1 := Nat.mul_le_mul_left (6*t) le
  have b2 := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 6 tu)
  have b3 := Nat.mul_le_mul_right (d-D) (show 12≤6*t by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at b3
  omega

theorem firstLength (win : Window) (est : Estimate) (rep : Represents b d (m::xs))
    (deep : Deep (value (m::xs))) : d≤60 := by
  obtain ⟨l,h⟩ := high win rep deep
  have sm := indexCap est rep deep
  by_cases a : 1024≤m
  · have := (Nat.le_log2 (by omega : m≠0)).mpr (show 2^10≤m by omega)
    exact Nat.le_of_lt_succ (length (D:=61) (t:=36) rep
      (slope (L:=16) (a:=36) (by omega) (by decide) (by decide))
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide))
  by_cases a' : 64≤m
  · have := (Nat.le_log2 (by omega : m≠0)).mpr (show 2^6≤m by omega)
    exact Nat.le_of_lt_succ (length (D:=61) (t:=20) rep
      (slope (L:=10) (a:=22) (by omega) (by decide) (by decide))
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact Nat.le_of_lt_succ (length (D:=61) (t:=14) rep
    (slope (L:=6) (a:=18) (by omega) (by decide) (by decide))
    l (by decide) (by decide) (by decide) (by decide) (by decide))

end DoubleFactorial.Odd.Five
#print axioms DoubleFactorial.Odd.Five.firstLength
