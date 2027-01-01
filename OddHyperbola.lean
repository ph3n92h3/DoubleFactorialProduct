import OddRootCell

/-! Encode triples with abc≤N by two binary lengths and one integer below N. -/
namespace DoubleFactorial.Odd.Cycle

def widths (N : Nat) := N.log2+1
def volume (N : Nat) := widths N * widths N * N

private theorem joinLt {x y a b : Nat} (u : x<a) (v : y<b) : x*b+y<a*b := by
  have t := Nat.mul_le_mul_right b (show x+1≤a from u)
  rw [Nat.succ_mul] at t
  omega

private theorem tailLt {a : Nat} (h : 0<a) : a-2^a.log2<2^a.log2 := by
  have t : a<2^(a.log2+1) := Nat.lt_of_not_ge
    (fun e => Nat.not_succ_le_self _ ((Nat.le_log2 (by omega)).mpr e))
  rw [Nat.pow_succ] at t
  omega

theorem widthMono {a N : Nat} (ha : 0<a) (le : a≤N) : widths a ≤ widths N :=
  Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega : a≠0)) le))

namespace Triple

private def index (z : Triple) : Nat :=
  ((z.c-1)*2^z.b.log2+(z.b-2^z.b.log2))*2^z.a.log2+(z.a-2^z.a.log2)

def code (N : Nat) (z : Triple) : Nat :=
  (z.a.log2*widths N+z.b.log2)*N + index z

private theorem indexLt {z : Triple} {N : Nat} (v : z.Fits N) : index z < N := by
  obtain ⟨a,b,c,k⟩ := v
  have h := joinLt (joinLt (by omega : z.c-1<z.c) (tailLt b)) (tailLt a)
  apply Nat.lt_of_lt_of_le h
  apply Nat.le_trans _ k
  rw [Nat.mul_comm (z.a*z.b),Nat.mul_comm z.a,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega)))
    (Nat.log2_self_le (by omega))

private theorem limits {z : Triple} {N : Nat} (v : z.Fits N) :
    z.a.log2<widths N ∧ z.b.log2<widths N := by
  obtain ⟨a,b,c,k⟩ := v
  have m := Nat.le_trans (Nat.le_mul_of_pos_right _ c) k
  exact ⟨widthMono a (Nat.le_trans (Nat.le_mul_of_pos_right _ b) m),
    widthMono b (Nat.le_trans (Nat.le_mul_of_pos_left _ a) m)⟩

theorem codeLt {z : Triple} {N : Nat} (v : z.Fits N) : code N z < volume N :=
  joinLt (joinLt (limits v).1 (limits v).2) (indexLt v)

theorem codeUnique {z w : Triple} {N : Nat} (v : z.Fits N) (u : w.Fits N)
    (e : code N z=code N w) : z=w := by
  obtain ⟨f,h⟩ := pack (indexLt v) (indexLt u) e
  obtain ⟨a,b⟩ := pack (limits v).2 (limits u).2 f
  have ta := tailLt v.1
  have tb := tailLt v.2.1
  have la := Nat.log2_self_le (Nat.ne_of_gt v.1)
  have lb := Nat.log2_self_le (Nat.ne_of_gt v.2.1)
  have ra := Nat.log2_self_le (Nat.ne_of_gt u.1)
  have rb := Nat.log2_self_le (Nat.ne_of_gt u.2.1)
  unfold index at h
  rw [a,b] at h
  rw [a] at ta la
  rw [b] at tb lb
  obtain ⟨g,h1⟩ := pack ta (tailLt u.1) h
  obtain ⟨h3,h2⟩ := pack tb (tailLt u.2.1) g
  have lc := v.2.2.1
  have rc := u.2.2.1
  have az : z.a=w.a := by omega
  have bz : z.b=w.b := by omega
  have cz : z.c=w.c := by omega
  cases z; cases w; simp_all

end Triple

theorem divisorPeriod {D r δ : Nat} (eq : D=r*r+δ) (md : D%4=3) (free : Free D)
    (hd : 0<δ) (top : δ≤2*r) :
    ∃ n, 0<n ∧ n≤volume (2*r) ∧ walk r δ n=walk r δ 0 := by
  have key := fun i => matchExists eq md free (valid hd top i)
  let z := fun i => (key i).choose
  have ok : ∀ i, (z i).Fits (2*r) ∧ Match r δ (walk r δ i) (z i) :=
    fun i => (key i).choose_spec
  apply Classical.byContradiction
  intro bad
  apply Uniform.pigeon (volume (2*r)) (fun i => Triple.code (2*r) (z i)+1)
  · exact fun i _ => ⟨Nat.succ_pos _, Triple.codeLt (ok i).1⟩
  intro i j l hj h
  have e := Triple.codeUnique (ok i).1 (ok j).1 (Nat.succ.inj h)
  have s := matchUnique (valid hd top i) (valid hd top j) (ok i).2 (by rw [e]; exact (ok j).2)
  obtain ⟨n,a,b,c⟩ := returnOfCollision hd top l s
  exact bad ⟨n,a,Nat.le_trans b hj,c⟩

namespace Triple

private def subIndex (z : Triple) := (z.b-1)*2^z.a.log2+(z.a-2^z.a.log2)

private def word (z : Triple) (j : Nat) := (2*subIndex z+1)*2^j

def place (N : Nat) (z : Triple) (j : Nat) := z.a.log2*(2*N)+word z j

private theorem wordLt {N j : Nat} {z : Triple} (f : z.Fits N) (lim : z.a*z.b*2^j≤N) :
    word z j<2*N := by
  have b : subIndex z<z.a*z.b := by
    apply Nat.lt_of_lt_of_le (joinLt (show z.b-1<z.b from Nat.sub_lt f.2.1 (by decide)) (tailLt f.1))
    rw [Nat.mul_comm z.a]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt f.1))
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (show 2*subIndex z+1<2*(z.a*z.b) by omega) (Nat.two_pow_pos j))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ lim

theorem placeLt {N j : Nat} {z : Triple} (f : z.Fits N) (lim : z.a*z.b*2^j≤N) :
    place N z j<widths N*(2*N) := joinLt (limits f).1 (wordLt f lim)

private theorem powLE {x y i j : Nat}
    (h : (2*x+1)*2^i=(2*y+1)*2^j) : j≤i := by
  apply Nat.le_of_not_gt
  intro l
  have e := Nat.pow_dvd_pow 2 (show i+1≤j from l)
  have u := Nat.dvd_mul_left_of_dvd e (2*y+1)
  rw [← h,Nat.pow_succ',Nat.mul_comm 2 (2^i),Nat.mul_comm (2*x+1)] at u
  have : 2 ∣ 2*x+1 := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos i) u
  omega

theorem placeUnique {N i j : Nat} {z w : Triple} (f : z.Fits N) (g : w.Fits N)
    (lim : z.a*z.b*2^i≤N) (top : w.a*w.b*2^j≤N) (cz : z.c=1) (cw : w.c=1)
    (e : place N z i=place N w j) : z=w ∧ i=j := by
  obtain ⟨l,h⟩ := pack (wordLt f lim) (wordLt g top) e
  have t := Nat.le_antisymm (powLE h.symm) (powLE h)
  subst j
  refine ⟨?_,rfl⟩
  have eq : subIndex z=subIndex w := by
    have k := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos i) (show
      (2*subIndex z+1)*2^i=(2*subIndex w+1)*2^i from h)
    omega
  have a := tailLt f.1
  have b := Nat.log2_self_le (Nat.ne_of_gt f.1)
  have d := Nat.log2_self_le (Nat.ne_of_gt g.1)
  unfold subIndex at eq
  rw [l] at eq a b
  obtain ⟨eb,ea⟩ := pack a (tailLt g.1) eq
  have la := f.2.1
  have lb := g.2.1
  have az : z.a=w.a := by omega
  have bz : z.b=w.b := by omega
  cases z; cases w; simp_all

end Triple

end DoubleFactorial.Odd.Cycle
#print axioms DoubleFactorial.Odd.Cycle.divisorPeriod
