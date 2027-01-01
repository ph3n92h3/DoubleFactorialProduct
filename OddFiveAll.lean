import OddFiveSize
import OddFiveRelations

/-! Simultaneous exclusion at all lengths. No endpoint ledger is used. -/
namespace DoubleFactorial.Odd.Five
open Rank Uniform

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {b d m : Nat} {xs : List Nat}

private def floor3 (u : Nat) :=
  half (u/3)+half (u/3/3)+half (u/3/3/3)+half (u/3/3/3/3)

private def prices (a N : Nat) :=
  (List.range (N/2+1)).all (fun i => decide (df (2*i+1) ≤ 2^(a*floor3 (2*i+1))))

private theorem short {a N : Nat} (h : prices a N=true) (le : m≤N) : Slope a m := by
  intro u ou hu
  have z := List.all_eq_true.mp h (u/2) (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq,show 2*(u/2)+1=u by omega] at z
  apply Nat.le_trans z
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  rw [recEq (by decide : 1<3) u,recEq (by decide : 1<3) (u/3),
    recEq (by decide : 1<3) (u/3/3),recEq (by decide : 1<3) (u/3/3/3)]
  unfold floor3; omega

private theorem width125 : prices 12 125=true := by decide +kernel
private theorem width51 : prices 9 51=true := by decide +kernel
private theorem width21 : prices 8 21=true := by decide +kernel
private theorem width15 : prices 7 15=true := by decide +kernel

private theorem covers {N R p : Nat} (o : N%2=1) (cover : df N ∣ R^64)
    (pr : PrimeDivisor p) (l : 1<p) (op : p%2=1) (le : p≤N) : p ∣ R := by
  have f := Nat.dvd_trans (inDf pr l op o le) cover
  exact (pr.2 R).elim id (fun t => False.elim (Nat.ne_of_gt l ((t.pow_right 64).eq_one_of_dvd f)))

private theorem cap (est : Estimate) (rep : Represents b d (m::xs)) (deep : Deep (value (m::xs)))
    (N U R S L K H : Nat) (n : m≤N) (u : d≤U+2)
    (on' : N%2=1) (ou : U%2=1) (pr : 0<R) (ps : 0<S)
    (cR : df N ∣ R^64) (cS : df U ∣ S^64) (l : R≤2^L) (k : S≤2^K)
    (hh : 2≤H) (num : 6000000+694*(270*L+466*K)≤69*693*(2*H-1)) :
    b+2*d<2^H := by
  apply endpoint (by have := rep.2.2.1; omega) hh
  exact (tail est rep deep ps (fun _ pq q oq y => covers ou cS pq q oq (by omega))).2
    R L K H pr l k (fun _ pq q oq y => covers on' cR pq q oq (by omega)) num

private theorem base (rep : Represents b d (m::xs)) (deep : Deep (value (m::xs)))
    (p T : Nat) (ok : trial p=true) (le : p≤m) (pow : 3^T ∣ df p^5) :
    df p^5 ∣ value (m::xs) ∧ T≤total 3 (m::xs) := by
  have pr := prime ok
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at ok
  have f := forced rep deep pr ok.1.1 ok.1.2.1 le
  exact ⟨f,((valueExact Orders.three (by decide) (by decide) (headChain rep)).iff (by decide)).mp
    (Nat.dvd_trans pow f)⟩

private theorem reject (rep : Represents b d (m::xs)) (big : 14≤(b+2*d).log2)
    {g : Identity} {D : Nat} (ok : g.fits D=true) (hi : d≤D) (size : D≤27)
    (high : b+2*d<2^g.H) (f : df g.p^5 ∣ value (m::xs)) (k : g.t≤total 3 (m::xs)) : False := by
  have z := (Nat.le_log2 (by have := rep.1; omega : b+2*d≠0)).mp big
  exact Identity.excludeBlock ok rep.2.1 (by have := rep.2.2.1; omega) hi (by omega)
    rep.2.2.2.2.2 high f (((valueExact Orders.three (by decide) (by decide)
      (headChain rep)).iff (by decide)).mpr k)

private theorem largest (win : Window) (est : Estimate) (rep : Represents b d (m::xs))
    (deep : Deep (value (m::xs))) : m<127 := by
  apply Nat.lt_of_not_ge
  intro large
  have big := (high win rep deep).1
  have len := firstLength win est rep deep
  have limit := indexCap est rep deep
  have a := slope (L:=16) (m:=m) (a:=36) (by omega) (by decide) (by decide)
  have z := (sandwich rep a (by omega)).2
  obtain ⟨f,k⟩ := base rep deep 127 155 (by decide +kernel) large (by decide +kernel)
  have hd : d≤27 := Nat.le_of_lt_succ (length (D:=28) (t:=148) rep a (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide))
  have cS : df 27 ∣ 111546435^64 := by decide +kernel
  have up := ceiling est rep deep (by decide : 0<111546435) (by decide : 111546435≤2^27)
    (fun _ pq q oq y => covers (by decide) cS pq q oq (by omega))
  exact reject rep big check911 hd (by decide) up f k

private theorem medium (win : Window) (est : Estimate) (rep : Represents b d (m::xs))
    (deep : Deep (value (m::xs))) : m<53 := by
  have limit := largest win est rep deep
  have om := (headChain rep).2.1
  have big := (high win rep deep).1
  have a := short width125 (m:=m) (by omega)
  have len := length (D:=21) (t:=14) rep a big (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Nat.lt_of_not_ge
  intro large
  have z := (sandwich rep a (by omega)).2
  obtain ⟨f,k⟩ := base rep deep 53 65 (by decide +kernel) large (by decide +kernel)
  have hd := length (D:=11) (t:=82) rep a (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have up := cap est rep deep 125 9 15805027320208803894072603145771831246637343495 105 154 7 389
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact reject rep big check389 (by omega) (by decide) up f k

private theorem under23 (win : Window) (est : Estimate) (rep : Represents b d (m::xs))
    (deep : Deep (value (m::xs))) : m<23 := by
  have limit := medium win est rep deep
  have om := (headChain rep).2.1
  have big := (high win rep deep).1
  have a := short width51 (m:=m) (by omega)
  have len := length (D:=12) (t:=14) rep a big (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Nat.lt_of_not_ge
  intro large
  have z := (sandwich rep a (by omega)).2
  obtain ⟨f,k⟩ := base rep deep 23 25 (by decide +kernel) large (by decide +kernel)
  have hd := length (D:=9) (t:=29) rep a (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases mid : 29≤m
  · obtain ⟨f',k'⟩ := base rep deep 29 40 (by decide +kernel) mid (by decide +kernel)
    have up := cap est rep deep 51 7 307444891294245705 105 59 7 203 (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject rep big check203 (by omega) (by decide) up f' k'
  have up := cap est rep deep 27 7 111546435 105 27 7 140 (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact reject rep big check140 (by omega) (by decide) up f k

private theorem boost (rep : Represents b d (m::xs)) (hd : 3≤d) {a H : Nat}
    (s : Slope a m) (lo : ¬ b+2*d<2^H) (ph : 2≤H) :
    (H-2)*3≤a*total 3 (m::xs) := by
  have l := (Nat.le_log2 (by omega : b+2*d≠0)).mpr (Nat.le_of_not_gt lo)
  exact Nat.le_trans (Nat.mul_le_mul (by omega : H-2≤(b+2*d).log2-2) hd)
    (sandwich rep s (by omega)).1

private theorem under17 (win : Window) (est : Estimate) (rep : Represents b d (m::xs))
    (deep : Deep (value (m::xs))) (hd : 3≤d) : m<17 := by
  have limit := under23 win est rep deep
  have om := (headChain rep).2.1
  have big := (high win rep deep).1
  have a := short width21 (m:=m) (by omega)
  have len := length (D:=10) (t:=14) rep a big (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Nat.lt_of_not_ge
  intro large
  have z := (sandwich rep a (by omega)).2
  obtain ⟨f,k⟩ := base rep deep 17 20 (by decide +kernel) large (by decide +kernel)
  have bound := length (D:=8) (t:=23) rep a (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases low : b+2*d<2^96
  · exact reject rep big check96 (by omega) (by decide) low f k
  have reach := boost rep hd a low (by decide)
  have up := cap est rep deep 21 5 4849845 15 23 4 122 (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact reject rep big check122 (by omega) (by decide) up f (show 36≤total 3 (m::xs) by omega)

theorem long (win : Window) (est : Estimate) (rep : Represents b d (m::xs))
    (hd : 3≤d) : ¬ Deep (value (m::xs)) := by
  intro deep
  have limit := under17 win est rep deep hd
  have om := (headChain rep).2.1
  have big := (high win rep deep).1
  have a := short width15 (m:=m) (by omega)
  have len := length (D:=9) (t:=14) rep a big (by decide) (by decide) (by decide) (by decide) (by decide)
  have z := (sandwich rep a (by omega)).2
  obtain ⟨f,k⟩ := base rep deep 13 15 (by decide +kernel) (initial rep deep) (by decide +kernel)
  have bound := length (D:=8) (t:=16) rep a (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases low : b+2*d<2^60
  · exact reject rep big check60 (by omega) (by decide) low f k
  have l := (Nat.le_log2 (by omega : b+2*d≠0)).mpr (Nat.le_of_not_gt low)
  have last := length (D:=6) (t:=60) rep a l
    (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases mid : b+2*d<2^80
  · have reach := boost rep hd a low (by decide)
    exact reject rep big check80 (by omega) (by decide) mid f (show 25≤total 3 (m::xs) by omega)
  have reach := boost rep hd a mid (by decide)
  have up := cap est rep deep 15 3 15015 3 14 2 98 (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact reject rep big check98 (by omega) (by decide) up f (show 34≤total 3 (m::xs) by omega)

theorem allLengths (win : Window) (est : Estimate) (rep : Represents b d (m::xs)) :
    ¬Deep (value (m::xs)) := by
  by_cases e : d=2
  · subst d; exact noDeep est.pair rep
  exact long win est rep (by have := rep.2.2.1; omega)

/-- A prime occurring to order at least five forces a larger prime of order
    at most four in the same block. -/
theorem higher (win : Window) (est : Estimate) (rep : Represents b d (m::xs))
    {p : Nat} (pr : PrimeDivisor p) (op : p%2=1) (l : 1<p) (dv : p^5 ∣ value (m::xs)) :
    ∃ q, PrimeDivisor q ∧ p<q ∧ q%2=1 ∧ q ∣ value (m::xs) ∧ ¬ q^5 ∣ value (m::xs) := by
  apply Classical.byContradiction
  intro no
  apply allLengths win est rep
  intro q qr h oq hit
  by_cases t : p<q
  · exact Classical.byContradiction fun miss => no ⟨q,qr,t,oq,hit,miss⟩
  have f := (primePowerIff (w:=value (m::xs)) pr op l (headChain rep) (by decide : 0<1)
    (by rw [Nat.pow_one]) 5).mp dv
  obtain ⟨a,e⟩ := inDf qr h oq op (by omega : q≤p)
  rw [e,Nat.mul_pow] at f
  exact Nat.dvd_trans (Nat.dvd_mul_right ..) f

end DoubleFactorial.Odd.Five
#print axioms DoubleFactorial.Odd.Five.allLengths
#print axioms DoubleFactorial.Odd.Five.higher
#print axioms DoubleFactorial.Odd.Five.long
