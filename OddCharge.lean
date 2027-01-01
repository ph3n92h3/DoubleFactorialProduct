import OddHyperbola

/-! The linear form m*c+q*d is unchanged by subtraction. Charge only the
    reciprocal steps in the continued fraction, by the bit length of N/q. -/
namespace DoubleFactorial.Odd.Cycle

def charge (N : Nat) (s : Cell) := if s.q≤s.m-s.q then 0 else widths (N/s.q)

def weight (r δ : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => weight r δ i + charge (2*r) (walk r δ i)

def allowance (N : Nat) := widths N*(2*N)

private theorem ticket {r δ n k : Nat} (hd : 0<δ) (top : δ≤2*r)
    (small : k<weight r δ n) :
    ∃ i j, i<n ∧ k=weight r δ i+j ∧ (walk r δ i).m/(walk r δ i).q=1 ∧
      (walk r δ i).q*2^j≤2*r := by
  induction n with
  | zero => rw [weight] at small; omega
  | succ n ih =>
    rw [weight] at small
    by_cases h : k<weight r δ n
    · obtain ⟨i,j,l,e,u,v⟩ := ih h
      exact ⟨i,j,by omega,e,u,v⟩
    let s := walk r δ n
    have v : Valid r δ s := valid hd top n
    obtain ⟨p,l,t,_⟩ := v
    have hq : 0<2*r/s.q := Nat.div_pos (by omega) p
    change k<weight r δ n+charge (2*r) s at small
    unfold charge widths at small
    split at small
    · omega
    refine ⟨n,k-weight r δ n,by omega,by omega,?_,?_⟩
    · change s.m/s.q=1
      have lo : 1≤s.m/s.q := Nat.div_pos l p
      have hi : s.m/s.q<2 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
      omega
    change s.q * 2^(k-weight r δ n)≤2*r
    rw [Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le p).mp
    exact (Nat.le_log2 (by omega : 2*r/s.q≠0)).mp (by omega)

private theorem weightBound {D r δ n : Nat} (eq : D=r*r+δ) (md : D%4=3) (free : Free D)
    (hd : 0<δ) (top : δ≤2*r)
    (distinct : ∀ i j, i<n → j<n → walk r δ i=walk r δ j → i=j) :
    weight r δ n ≤ allowance (2*r) := by
  apply Nat.le_of_not_gt
  intro big
  let N := 2*r
  let K := allowance N
  have data (k : Nat) (hk : k≤K) : ∃ t : Nat × Nat × Triple,
      t.1<n ∧ k=weight r δ t.1+t.2.1 ∧ t.2.2.c=1 ∧
      t.2.2.Fits N ∧ t.2.2.a*t.2.2.b*2^t.2.1≤N ∧ Match r δ (walk r δ t.1) t.2.2 := by
    obtain ⟨i,j,l,e,one,low⟩ := ticket hd top (Nat.lt_of_le_of_lt hk big)
    obtain ⟨z,zv,m⟩ := matchExists eq md free (valid hd top i)
    refine ⟨(i,j,z),l,e,m.2.1.trans one,zv,?_,m⟩
    change z.a*z.b*2^j≤2*r
    rwa [m.1]
  let pick := fun k => if h : k≤K then (data k h).choose else (0,0,⟨0,0,0⟩)
  have known (k : Nat) (hk : k≤K) : (pick k).1<n ∧
      k=weight r δ (pick k).1+(pick k).2.1 ∧ (pick k).2.2.c=1 ∧
      (pick k).2.2.Fits N ∧ (pick k).2.2.a*(pick k).2.2.b*2^(pick k).2.1≤N ∧
      Match r δ (walk r δ (pick k).1) (pick k).2.2 := by
    unfold pick
    rw [dite_eq_left hk]
    exact (data k hk).choose_spec
  apply Uniform.pigeon K (fun k => Triple.place N (pick k).2.2 (pick k).2.1+1)
  · intro k h
    obtain ⟨_,_,_,v,l,_⟩ := known _ h
    exact ⟨Nat.succ_pos _, Triple.placeLt v l⟩
  intro i j lt hj h
  obtain ⟨il,ie,ic,iv,it,im⟩ := known i (by omega)
  obtain ⟨jl,je,jc,jv,jt,jm⟩ := known j hj
  obtain ⟨k,w⟩ := Triple.placeUnique iv jv it jt ic jc (Nat.succ.inj h)
  rw [k] at im
  have al := distinct _ _ il jl (matchUnique (valid hd top _) (valid hd top _) im jm)
  rw [al,w] at ie
  omega

theorem cheapReturn {D r δ : Nat} (eq : D=r*r+δ) (md : D%4=3) (free : Free D)
    (hd : 0<δ) (top : δ≤2*r) :
    ∃ n, 0<n ∧ walk r δ n=walk r δ 0 ∧ weight r δ n ≤ allowance (2*r) := by
  obtain ⟨n,pn,lim,ret⟩ := divisorPeriod eq md free hd top
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ i, 0<i ∧ i<n ∧ walk r δ i=walk r δ 0
    · obtain ⟨i,p,l,h⟩ := earlier
      exact ih i l p (Nat.le_trans (Nat.le_of_lt l) lim) h
    refine ⟨n,pn,ret,weightBound eq md free hd top ?_⟩
    intro i j li lj e
    rcases Nat.lt_trichotomy i j with l|l|l
    · obtain ⟨k,p,u,h⟩ := returnOfCollision hd top l e
      exact False.elim (earlier ⟨k,p,by omega,h⟩)
    · exact l
    obtain ⟨k,p,u,h⟩ := returnOfCollision hd top l e.symm
    exact False.elim (earlier ⟨k,p,by omega,h⟩)

end DoubleFactorial.Odd.Cycle
#print axioms DoubleFactorial.Odd.Cycle.cheapReturn
