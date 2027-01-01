import OddThirteen

/-! Linear identities in prime power residues. The checker proves
    an exclusion for all odd endpoints at once using OddGap.sound. -/
namespace DoubleFactorial.Odd.Five

def trial (p : Nat) := decide (1<p ∧ p%2=1 ∧ p<144) &&
  (List.range 10).all (fun i => decide (i+2=p ∨ ¬i+2 ∣ p))

theorem prime {p : Nat} (ok : trial p=true) : PrimeDivisor p := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Orders.byFactors ok.1.1
  intro u v e a b
  have low (t : Nat) (l : 1<t) (lt : t<p) (dv : t ∣ p) : 12≤t := by
    apply Nat.le_of_not_gt
    intro bad
    have h := List.all_eq_true.mp ok.2 (t-2) (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq,Nat.sub_add_cancel (by omega : 2≤t)] at h
    exact (h.resolve_left (by omega)) dv
  have ul : u<p := by rw [e]; simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left b (by omega : 0<u)
  have vl : v<p := by rw [e,Nat.mul_comm]; simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left a (by omega : 0<v)
  have := Nat.mul_le_mul (low u a ul ⟨v,e⟩) (low v b vl ⟨u,by rw [Nat.mul_comm]; exact e⟩)
  omega

abbrev Datum := Nat × Nat × Nat × Nat

def toTerm (u : Datum) : OddGap.Term := (u.1^u.2.1,u.2.2)

/-- A proposed correction. The checker verifies the factorial nondivisibility
    itself, so there is no upper bound on D in the soundness theorem. -/
def loss (D p : Nat) := (D-1)/p+(D-1)/p/p+(D-1)/p/p/p

def correct (D p : Nat) (u : Datum) :=
  trial u.1 && decide (u.1^(loss D u.1+u.2.1) ∣ df p^5 ∧
    ¬u.1^(loss D u.1+1) ∣ fact (D-1))

private theorem factMono {d D : Nat} (h : d≤D) : fact d ∣ fact D := by
  induction D with
  | zero => rw [show d=0 by omega]; exact Nat.dvd_refl _
  | succ n ih =>
    by_cases e : d=n+1
    · rw [e]; exact Nat.dvd_refl _
    exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

private theorem place {b d D p e : Nat} (lo : 1≤d) (hi : d≤D) (ok : trial p=true)
    (dv : p^(loss D p+e) ∣ block b d) (miss : ¬p^(loss D p+1) ∣ fact (D-1)) :
    OddGap.Slot (b+2*d) D (p^e) := by
  have h := ok
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at h
  apply slot lo hi
  refine ⟨p,loss D p,e,prime ok,?_,rfl,dv,?_⟩
  · exact ((Orders.two.2 p).resolve_left (by omega)).symm
  exact fun z => miss (Nat.dvd_trans z (factMono (by omega)))

structure Identity where
  p : Nat
  t : Nat
  H : Nat
  a : Nat
  terms : List Datum

def Identity.fits (g : Identity) (D : Nat) :=
  decide (loss D 3≤g.t ∧ ¬3^(loss D 3+1) ∣ fact (D-1)) &&
    g.terms.all (correct D g.p) &&
    OddGap.check g.H D (3^(g.t-loss D 3)) g.a (g.terms.map toTerm)

theorem Identity.excludeBlock {g : Identity} {b d D w : Nat} (ok : g.fits D=true)
    (ob : b%2=1) (lo : 1≤d) (hi : d≤D) (big : 2*(D-1)<b+2*d) (eq : block b d=w)
    (high : b+2*d<2^g.H) (f : df g.p^5 ∣ w) (pow : 3^g.t ∣ w) : False := by
  simp only [Identity.fits,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply OddGap.sound ok.2 big (by omega) high
  rw [← eq] at pow f
  refine ⟨place lo hi (by decide +kernel) ?_ ok.1.1.2,?_⟩
  · rwa [Nat.add_sub_of_le ok.1.1.1]
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have z := List.all_eq_true.mp ok.1.2 v hv
  rw [correct,Bool.and_eq_true,decide_eq_true_eq] at z
  exact place lo hi z.1 (Nat.dvd_trans z.2.1 f) z.2.2

def Identity.check (g : Identity) := g.fits 2

theorem Identity.exclude {g : Identity} (ok : g.check=true) {b w : Nat} (ob : b%2=1)
    (eq : block b 2=w) (high : b+4<2^g.H) (f : df g.p^5 ∣ w) (pow : 3^g.t ∣ w) : False :=
  Identity.excludeBlock (D:=2) (g:=g) ok ob (by decide) (by decide) (by omega) eq high f pow

def id0 : Identity := ⟨13,15,73,45,[(5,5,60,0),
    (7,5,0,2887),
    (11,5,4478,0),
    (13,5,7323,0)]⟩
theorem ok0 : id0.check=true := by decide +kernel

def mid : Identity := ⟨13,21,85,223,[(5,5,91,0),
    (7,5,1793,0),
    (11,5,0,1462),
    (13,5,0,58386)]⟩
theorem okMid : mid.check=true := by decide +kernel

def id1 : Identity := ⟨13,25,91,7,[(5,5,0,101),
    (7,5,0,1288),
    (11,5,45195,0),
    (13,5,7439,0)]⟩
theorem ok1 : id1.check=true := by decide +kernel

def id2 : Identity := ⟨17,20,109,18813,[(5,10,422209,0),
    (7,5,0,180),
    (11,5,0,10893),
    (13,5,2364,0),
    (17,5,0,91637)]⟩
theorem ok2 : id2.check=true := by decide +kernel

def id3 : Identity := ⟨23,25,145,180961551717,[(5,10,61108,0),
    (7,10,4013,0),
    (11,5,1209,0),
    (13,5,0,1393),
    (17,5,5150,0),
    (19,5,0,19552),
    (23,5,0,22929)]⟩
theorem ok3 : id3.check=true := by decide +kernel

def id4 : Identity := ⟨29,40,179,36967542676453343678941,[(5,20,0,11116431637),
    (7,10,0,34125),
    (11,5,8,0),
    (13,5,272,0),
    (17,5,0,246),
    (19,5,0,192),
    (23,5,900,0),
    (29,5,5737,0)]⟩
theorem ok4 : id4.check=true := by decide +kernel

end DoubleFactorial.Odd.Five
#print axioms DoubleFactorial.Odd.Five.Identity.exclude
#print axioms DoubleFactorial.Odd.Five.ok4
