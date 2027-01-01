import OddContinuant

/-! A sublinear bound for the period of the subtractive continued fraction.
    The determinant estimate works even for non-squarefree discriminants. -/
namespace DoubleFactorial.Odd.Cycle

/-- Three roots of the same monic quadratic modulo q have Vandermonde
    determinant divisible by q, with no primality assumption on q. -/
theorem determinant {r δ q a b c i j k : Nat}
    (ha : Valid r δ ⟨q,a,i⟩) (hb : Valid r δ ⟨q,b,j⟩) (hc : Valid r δ ⟨q,c,k⟩)
    (ab : a<b) (bc : b<c) : q ∣ (b-a)*(c-b)*(c-a) := by
  have u := ha.2.2.2
  have v := hb.2.2.2
  have w := hc.2.2.2
  dsimp at u v w
  let x := b-a
  let y := c-b
  have eb : b=a+x := by omega
  have ec : c=a+x+y := by omega
  rw [eb] at v
  rw [ec] at w
  have h : q*((x+y)*j)=q*(y*i+x*k)+x*y*(x+y) := by grind
  have t := (Nat.dvd_add_right (Nat.dvd_mul_right q (y*i+x*k))).mp
    (h ▸ Nat.dvd_mul_right q ((x+y)*j) : q ∣ q*(y*i+x*k)+x*y*(x+y))
  rw [show c-a=x+y by omega]
  exact t

private theorem distance {x z L : Nat} (hx : 0<x) (hz : 0<z) (pos : 0<L)
    (same : (x-1)/L=(z-1)/L) : z-x<L := by
  have a := Nat.mod_add_div (x-1) L
  have b := Nat.mod_add_div (z-1) L
  rw [same] at a
  have := Nat.mod_lt (z-1) pos
  omega

private theorem sparse {r δ q a b c i j k L : Nat}
    (ha : Valid r δ ⟨q,a,i⟩) (hb : Valid r δ ⟨q,b,j⟩) (hc : Valid r δ ⟨q,c,k⟩)
    (ab : a<b) (bc : b<c) (big : L^3<q) (pos : 0<L)
    (same : (a-1)/L=(c-1)/L) : False := by
  have l : 0<a := Nat.lt_of_lt_of_le ha.1 ha.2.1
  have t := distance l (by omega : 0<c) pos same
  have v := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (by omega : 0<b-a) (by omega : 0<c-b)) (by omega : 0<c-a))
    (determinant ha hb hc ab bc)
  have h := Nat.mul_le_mul (Nat.mul_le_mul (by omega : b-a≤L)
    (by omega : c-b≤L)) (by omega : c-a≤L)
  rw [show L*L*L=L^3 by rw [Nat.pow_succ,Nat.pow_two]] at h
  omega

private def Earlier (r δ L : Nat) (s : Cell) : Prop :=
  ∃ a i, Valid r δ ⟨s.q,a,i⟩ ∧ a<s.m ∧ (a-1)/L=(s.m-1)/L

private theorem separates {r δ L q a b i j : Nat}
    (ha : Valid r δ ⟨q,a,i⟩) (hb : Valid r δ ⟨q,b,j⟩)
    (big : L^3<q) (pos : 0<L) (same : (a-1)/L=(b-1)/L)
    (flag : Earlier r δ L ⟨q,a,i⟩ ↔ Earlier r δ L ⟨q,b,j⟩) : a=b := by
  rcases Nat.lt_trichotomy a b with ab|h|ba
  · obtain ⟨c,k,hc,l,s⟩ := flag.mpr ⟨a,i,ha,ab,same⟩
    exact False.elim (sparse hc ha hb l ab big pos (s.trans same))
  · exact h
  obtain ⟨c,k,hc,l,s⟩ := flag.mp ⟨b,j,hb,ba,same.symm⟩
  exact False.elim (sparse hc hb ha l ba big pos (s.trans same.symm))

theorem pack {a b x y w : Nat} (hx : x<w) (hy : y<w)
    (eq : a*w+x=b*w+y) : a=b ∧ x=y := by
  have e : a=b := by
    rcases Nat.lt_trichotomy a b with t|t|t
    · have := Nat.mul_le_mul_right w (show a+1≤b from t)
      rw [Nat.succ_mul] at this
      omega
    · exact t
    have := Nat.mul_le_mul_right w (show b+1≤a from t)
    rw [Nat.succ_mul] at this
    omega
  exact ⟨e,by rw [e] at eq; omega⟩

private theorem packLt {a x L : Nat} (ha : a<L^4) (hx : x<L^3) :
    a*L^3+x<L^7 := by
  have t := Nat.mul_le_mul_right (L^3) (show a+1≤L^4 from ha)
  rw [Nat.succ_mul,← Nat.pow_add,show 4+3=7 by decide] at t
  omega

open Classical in
private noncomputable def compact (r δ L : Nat) (s : Cell) : Nat :=
  if s.q≤L^3 then 3*((s.m-1)*L^3+(s.q-1))+1
  else 3*((s.q-1)*L^3+(s.m-1)/L) + (if Earlier r δ L s then 2 else 3)

private theorem bounds {r δ L : Nat} {s : Cell} (v : Valid r δ s)
    (pos : 0<L) (top : 2*r≤L^4) :
    0<compact r δ L s ∧ compact r δ L s ≤ 3*L^7 := by
  have ⟨l,h,t,_⟩ := v
  have m : s.m-1<L^4 := by omega
  unfold compact
  split
  · have := packLt m (by omega : s.q-1<L^3)
    omega
  have b : (s.m-1)/L<L^3 := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [← Nat.pow_succ])
  have := packLt (by omega : s.q-1<L^4) b
  split <;> omega

theorem uniquePair {r δ : Nat} {s t : Cell} (v : Valid r δ s) (w : Valid r δ t)
    (q : s.q=t.q) (m : s.m=t.m) : s=t := by
  have ek : s.k=t.k := by
    apply Nat.eq_of_mul_eq_mul_left w.1
    have z := v.2.2.2
    rw [q,m] at z
    exact Nat.add_right_cancel (z.trans w.2.2.2.symm)
  cases s; cases t; simp_all

private theorem highIndex {r δ L : Nat} {s t : Cell} (v : Valid r δ s) (w : Valid r δ t)
    (pos : 0<L) (top : 2*r≤L^4) (big : L^3<s.q)
    (same : (s.q-1)*L^3+(s.m-1)/L=(t.q-1)*L^3+(t.m-1)/L)
    (flag : Earlier r δ L s ↔ Earlier r δ L t) : s=t := by
  have ⟨a,b,c,_⟩ := v
  have ⟨u,z,i,_⟩ := w
  have h (x : Nat) (l : 0<x) (h : x≤2*r) : (x-1)/L<L^3 :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rw [← Nat.pow_succ]; exact Nat.lt_of_lt_of_le (by omega : x-1<2*r) top)
  obtain ⟨q,j⟩ := pack (h s.m (by omega) c) (h t.m (by omega) i) same
  have eq : s.q=t.q := by omega
  apply uniquePair v w eq
  rcases s with ⟨q,m,k⟩
  rcases t with ⟨p,n,l⟩
  dsimp only at eq
  subst p
  exact separates v w big pos j flag

private theorem compactInjective {r δ L : Nat} {s t : Cell}
    (v : Valid r δ s) (w : Valid r δ t) (pos : 0<L) (top : 2*r≤L^4)
    (e : compact r δ L s=compact r δ L t) : s=t := by
  have ⟨a,b,c,_⟩ := v
  have ⟨u,z,i,_⟩ := w
  unfold compact at e
  by_cases sl : s.q≤L^3 <;> by_cases tl : t.q≤L^3 <;>
    simp only [sl,tl,ite_true,ite_false] at e
  · have h : (s.m-1)*L^3+(s.q-1)=(t.m-1)*L^3+(t.q-1) := by omega
    have := pack (by omega : s.q-1<L^3) (by omega : t.q-1<L^3) h
    exact uniquePair v w (by omega) (by omega)
  · split at e <;> omega
  · split at e <;> omega
  · apply highIndex v w pos top (by omega)
    · split at e <;> split at e <;> omega
    · by_cases es : Earlier r δ L s <;> by_cases et : Earlier r δ L t <;>
        simp only [es,et,ite_true,ite_false] at e ⊢ <;> first | trivial | omega | simp

theorem shortPeriod {r δ L : Nat} (hd : 0<δ) (top : δ≤2*r)
    (pos : 0<L) (span : 2*r≤L^4) :
    ∃ n, 0<n ∧ n≤3*L^7 ∧ walk r δ n=walk r δ 0 := by
  apply Classical.byContradiction
  intro bad
  apply Uniform.pigeon (3*L^7) (fun i => compact r δ L (walk r δ i))
  · exact fun i _ => bounds (valid hd top i) pos span
  intro i j l hj h
  obtain ⟨n,a,b,c⟩ := returnOfCollision hd top l
    (compactInjective (valid hd top i) (valid hd top j) pos span h)
  exact bad ⟨n,a,Nat.le_trans b hj,c⟩

/-- Every admissible coefficient D has a positive unit of logarithmic
    height O(D^(7/8)). No condition on its prime factors is imposed. -/
theorem denseUnit {D L : Nat} (modD : D%4=3) (bound : 4*D≤L^8) :
    ∃ s t, 0<t ∧ Units.UnitEq D s t ∧ s≤3^(4*L^7) := by
  obtain ⟨r,δ,pr,pd,top,eq⟩ := splitRoot modD
  have span : 2*r≤L^4 := by
    apply Nat.le_of_not_gt
    intro bad
    have k := Nat.mul_lt_mul_of_lt_of_le bad (Nat.le_of_lt bad) (by omega : 0<2*r)
    rw [← Nat.pow_add,show 4+4=8 by decide,Nat.mul_mul_mul_comm 2 r] at k
    omega
  have pos : 0<L := by
    by_cases a : L=0
    · rw [a] at span; omega
    omega
  obtain ⟨n,pn,t,ret⟩ := shortPeriod pd top pos span
  obtain ⟨c,d,pc,w,g⟩ := unitOfReturn modD pd top eq pn ret
  refine ⟨r*c+d,c,pc,g,?_⟩
  have k := Nat.pow_le_pow_right pos (by decide : 4≤7)
  have hb : r≤2^r := by
    suffices ∀ i : Nat, i≤2^i from this r
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega
  calc
    r*c+d ≤ r*(c+d) := by
      have := Nat.mul_le_mul_right d pr
      rw [Nat.mul_add]; omega
    _ ≤ 2^r * 2^n := Nat.mul_le_mul hb w
    _ = 2^(r+n) := (Nat.pow_add ..).symm
    _ ≤ 3^(4*L^7) := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _)
      (Nat.pow_le_pow_right (by decide) (by omega))

end DoubleFactorial.Odd.Cycle
#print axioms DoubleFactorial.Odd.Cycle.shortPeriod
#print axioms DoubleFactorial.Odd.Cycle.denseUnit
