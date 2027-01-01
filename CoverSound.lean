import CoverCheck
import OddClassification
import OddOrders

/-! Semantics of the certificate interpreter for coverage, independent of the
    equation defining a represented block. -/
namespace DoubleFactorial.Odd.Cover

private theorem factDvd {i j : Nat} (le : i≤j) : fact i ∣ fact j := by
  induction le with
  | refl => exact Nat.dvd_refl _
  | step _ ih => rw [fact]; exact Nat.dvd_mul_left_of_dvd ih _

private theorem checkedPrime {p : Nat} (ok : primeTest p = true) :
    1<p ∧ p%2=1 ∧ PrimeDivisor p ∧ p.Coprime 2 := by
  simp only [primeTest,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := ok
  have bad : ∀ u v, p=u*v → 1<u → 1<v → u≤24 → False := by
    intro u v h l t low
    have z := Nat.mul_le_mul_left u t
    rw [Nat.mul_succ,Nat.mul_one] at z
    have d := factDvd (i:=u) (j:=min (p-1) 24) (by omega)
    have f : u ∣ fact u := by
      cases u with
      | zero => omega
      | succ u => rw [fact]; exact Nat.dvd_mul_right _ _
    have g := Nat.dvd_gcd (show u ∣ p from ⟨v,h⟩) (Nat.dvd_trans f d)
    rw [e] at g
    have := Nat.dvd_one.mp g
    omega
  refine ⟨by omega,b,Orders.byFactors (by omega) ?_,?_⟩
  · intro u v eq hu hv
    by_cases s : u≤24
    · exact bad u v eq hu hv s
    by_cases t : v≤24
    · exact bad v u (by rw [Nat.mul_comm]; exact eq) hv hu t
    have := Nat.mul_le_mul (show 25≤u by omega) (show 25≤v by omega)
    omega
  · exact ((Orders.two.2 p).resolve_left (by omega)).symm

structure Input (c d m : Nat) (xs : List Nat) : Prop where
  large : 65536≤c
  two : 2≤d
  seven : 7≤m
  height : HeightBounds c d m
  sorted : chain m (m::xs)
  low : (2^(c.log2-1))^d<value (m::xs)
  high : value (m::xs)≤c^d
  required : ∀ q, Required (value (m::xs)) d q → q≤c

structure Fits (b : Box) (c d m : Nat) (xs : List Nat) : Prop extends Input c d m xs where
  left : b.l≤c.log2
  right : c.log2<b.h
  small : b.d≤d
  big : d≤b.D

structure Frame (b : Box) (c d m : Nat) (xs : List Nat) : Prop extends Fits b c d m xs where
  lower : b.r≤m/2
  upper : m/2≤b.n
  bound : b.n≤49999
  price : b.F<sumBy S (m::xs)

def Region.contains (t : Region) (ys : List Nat) :=
  t.x≤T 3 ys ∧ T 3 ys≤t.y ∧ t.z≤T 5 ys ∧ T 5 ys≤t.w

variable {b : Box} {c d m : Nat} {xs : List Nat} {t : Region}

theorem Fits.highPow (f : Fits b c d m xs) : c<2^b.h := by
  have g := f.large
  exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt f.right ((Nat.le_log2 (by omega)).mpr h))

theorem Frame.force (f : Frame b c d m xs) (inside : t.contains (m::xs))
    {v : Basis} {e : Nat} (good : v.good b=true) (ok : v.forces b t e=true) :
    e≤T v.p (m::xs) := by
  simp only [Basis.good,Bool.and_eq_true,List.all_eq_true] at good
  have hp := (checkedPrime good.1.1).1
  simp only [Basis.forces,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,
    List.any_eq_true] at ok
  rcases ok with ((l|⟨a,h⟩)|⟨a,h⟩)|⟨u,hu,pr⟩
  · exact Nat.le_trans l (headBound (by omega) f.lower xs)
  · rw [a]; exact Nat.le_trans h inside.1
  · rw [a]; exact Nat.le_trans h inside.2.2.1
  · apply Nat.le_of_not_gt
    intro l
    have g := Plane.sum (by omega : 0<v.p) (good.2 u hu) f.bound f.sorted f.upper
    exact Nat.not_le_of_lt f.price (Nat.le_trans g (Nat.le_trans
      (u.mono inside.2.1 inside.2.2.2 (by omega : T v.p (m::xs)≤e-1)) pr))

private theorem lost {p k D : Nat} (le : d≤D) (ok : loss p k D=true) :
    ¬p^(k+1) ∣ fact (d-1) := by
  intro dv
  have h := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv (factDvd (show d-1≤D-1 by omega)))
  simp [loss,h] at ok

theorem Frame.supply (f : Frame b c d m xs) (inside : t.contains (m::xs))
    {vs : List Basis} {es qs : List Nat}
    (all : ∀ v ∈ vs, v.good b=true) (ok : supplies b t vs es qs=true) :
    ∀ q ∈ qs, Required (value (m::xs)) d q := by
  induction es generalizing vs qs with
  | nil =>
    cases qs <;> simp [supplies] at ok ⊢
  | cons e es ih =>
    cases vs with
    | nil => simp [supplies] at ok
    | cons v vs =>
      have hv := all v (by simp)
      have tail : ∀ w ∈ vs, Basis.good w b=true := fun w hw => all w (List.mem_cons_of_mem _ hw)
      rw [supplies.eq_def] at ok
      cases eq : Nat.beq e 0 with
      | true =>
        simp only [eq,Bool.cond_true] at ok
        exact ih tail ok
      | false =>
        cases qs with
        | nil => simp [eq] at ok
        | cons q qs =>
          simp only [eq, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at ok
          intro r hr
          rcases List.mem_cons.mp hr with h|h
          · have l := f.force inside hv ok.1.2
            simp only [Basis.good,Bool.and_eq_true] at hv
            obtain ⟨hp,op,prime,co⟩ := checkedPrime hv.1.1
            exact ⟨v.p,v.k,e,prime,co,h.trans ok.1.1.symm,
              Nat.dvd_trans (Nat.pow_dvd_pow v.p l) (totalDiv hp op f.sorted),lost f.big hv.1.2⟩
          exact ih tail ok.2 r h

private theorem used {α : Type} {rows : List (List α)} {i j : Nat} {g : α → Bool}
    (ok : useRow rows i j g=true) : ∃ rs ∈ rows, ∃ v ∈ rs, g v=true := by
  unfold useRow at ok
  split at ok
  · contradiction
  next rs e =>
    split at ok
    · contradiction
    next v h => exact ⟨rs,List.mem_of_getElem? e,v,List.mem_of_getElem? h,ok⟩

def Hit (c d w : Nat) := GapApplies c d w ∨ DirectApplies c d w

theorem Frame.tree (f : Frame b c d m xs) (inside : t.contains (m::xs))
    (good : b.cols.all (fun v => v.good b)=true) {s : Tree} (ok : checkTree b s t=true) :
    Hit c d (value (m::xs)) := by
  have cols := List.all_eq_true.mp good
  have le := T5le (m::xs)
  have a := inside
  unfold Region.contains at a
  induction s generalizing t with
  | empty =>
    simp only [checkTree,Bool.or_eq_true,Nat.ble_eq] at ok
    omega
  | cutX p u v l r =>
    simp only [checkTree,Bool.and_eq_true] at ok
    by_cases x : T 3 (m::xs)≤p
    · apply l _ ok.1 <;> simp only [Region.contains] <;> omega
    · apply r _ ok.2 <;> simp only [Region.contains] <;> omega
  | cutY p u v l r =>
    simp only [checkTree,Bool.and_eq_true] at ok
    by_cases y : T 5 (m::xs)≤p
    · apply l _ ok.1 <;> simp only [Region.contains] <;> omega
    · apply r _ ok.2 <;> simp only [Region.contains] <;> omega
  | raiseY p s ih =>
    simp only [checkTree,Bool.and_eq_true,List.any_eq_true,Nat.beq_eq] at ok
    obtain ⟨⟨v,hv,e,h⟩,q⟩ := ok
    have t5 := f.force inside (cols v hv) h
    rw [e] at t5
    apply ih _ q <;> simp only [Region.contains] <;> omega
  | gap i j es =>
    rw [checkTree] at ok
    obtain ⟨rs,hr,v,hv,g⟩ := used ok
    simp only [Bool.and_eq_true,Nat.ble_eq] at g
    obtain ⟨⟨⟨d1,d2⟩,hi⟩,s⟩ := g
    have req := f.supply inside cols s
    left
    refine ⟨rs,hr,v,hv,Nat.le_trans f.big d1,d2,
      Nat.lt_of_lt_of_le f.highPow (Nat.pow_le_pow_right (by decide) hi),req _ (by simp),?_⟩
    exact fun u h => req _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,h,rfl⟩))
  | direct i j es =>
    rw [checkTree] at ok
    obtain ⟨rs,hr,v,hv,g⟩ := used ok
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at g
    obtain ⟨⟨⟨⟨d1,d2⟩,lo⟩,hi⟩,s⟩ := g
    have l := f.small
    have r := f.big
    have pos := f.large
    right
    refine ⟨rs,hr,v,hv,by omega,Nat.le_trans lo ((Nat.le_log2 (by omega)).mp f.left),
      Nat.lt_of_lt_of_le f.highPow hi,?_⟩
    exact fun u h => f.supply inside cols s _ (List.mem_map.mpr ⟨u,h,rfl⟩)

theorem Fits.frame (f : Fits b c d m xs) (ok : b.indexOK=true) : Frame b c d m xs := by
  simp only [Box.indexOK,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  have lg := f.large
  have left := f.left
  have two := f.two
  have seven := f.seven
  have small := f.small
  have big := f.big
  obtain ⟨max,_,_,floor⟩ := f.height
  obtain ⟨⟨lim,cut⟩,start⟩ := ok
  have lower : b.r≤m/2 := by
    rcases start with l|⟨range,fl⟩
    · omega
    have test : (bif b.D.beq 2 then pairFloors else tripleFloors) =
        (if d=2 then pairFloors else tripleFloors) := by
      by_cases t : b.D=2
      · simp [t,show d=2 by omega]
      · have e : b.D.beq 2=false := Bool.eq_false_iff.mpr (fun h => t (Nat.beq_eq.mp h))
        simp [e,show d≠2 by omega]
    rw [test,List.any_eq_true] at fl
    obtain ⟨z,hz,h⟩ := fl
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    have := floor z hz (by omega)
    omega
  have upper : m/2≤b.n := by
    rcases cut with cut|cut
    · omega
    apply Nat.le_of_not_gt
    intro lt
    have pm := f.sorted.2.1
    have h := (digits (b.n+1) (by omega)).2.1
    have p := Nat.pow_le_pow_left (show df (2*(b.n+1)+1)≤value (m::xs) from
      Nat.le_trans (mono (by omega : 2*(b.n+1)+1≤m))
        (Nat.le_mul_of_pos_right _ (positive xs))) 256
    have cl := Nat.lt_of_le_of_lt f.high (Nat.pow_lt_pow_left f.highPow (by omega : d≠0))
    have q := Nat.pow_lt_pow_left cl (by decide : 256≠0)
    rw [← Nat.pow_mul,← Nat.pow_mul] at q
    have ex := Nat.mul_le_mul_left b.h big
    rw [← Nat.mul_assoc,Nat.mul_comm (b.h*d) 256] at q
    have u := Nat.mul_le_mul_left 256 ex
    exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans h p) q)
      (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨f,lower,upper,lim,?_⟩
  have p := Nat.pow_lt_pow_left f.low (by decide : 256≠0)
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.mul_assoc,Nat.mul_comm _ 256,Nat.mul_comm (c.log2-1) d] at p
  have l := Nat.lt_of_lt_of_le p (sizeBound f.sorted (by omega))
  unfold Box.F
  rw [Nat.mul_assoc]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 256 (Nat.mul_le_mul small
    (Nat.sub_le_sub_right left 1)))
  exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_lt l (Nat.pow_le_pow_right (by decide) bad))

theorem Frame.hit (f : Frame b c d m xs) {k : Nat} {s : Tree}
    (low : b.lowOK=true) (high : b.highOK k=true)
    (cols : b.cols.all (fun v => v.good b)=true)
    (check : checkTree b s ⟨b.low,b.high,0,b.high⟩=true) :
    Hit c d (value (m::xs)) := by
  have l : b.low≤T 3 (m::xs) := by
    simp only [Box.lowOK,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at low
    rcases low with a|⟨a,p⟩
    · exact Nat.le_trans a (headBound (by decide) f.lower xs)
    have r := Plane.sum (by decide : 0<3) p f.bound f.sorted f.upper
    simp only [Plane.cost,Nat.zero_mul,Nat.add_zero] at r
    exact Nat.le_of_not_gt fun bad => Nat.not_le_of_lt f.price
      (Nat.le_trans r (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) a))
  have h : T 3 (m::xs)≤b.high := by
    simp only [Box.highOK,Bool.and_eq_true,Nat.ble_eq] at high
    apply Nat.le_of_not_gt
    intro bad
    have gt := Nat.lt_of_lt_of_le f.highPow high.2
    have g := f.large
    have lt : k≤b.high+1 := by
      apply Nat.le_of_not_gt
      intro z
      rw [Nat.sub_eq_zero_of_le (by omega),Nat.pow_zero] at gt
      omega
    apply Nat.not_le_of_lt gt
    apply f.required
    refine ⟨3,k,b.high+1-k,Orders.three,by decide,rfl,?_,lost f.big high.1⟩
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) (totalDiv (by decide) (by decide) f.sorted)
  exact f.tree ⟨l,h,Nat.zero_le _,Nat.le_trans (T5le _) h⟩ cols check

theorem Fits.valid (f : Fits b c d m xs) {k : Nat} {t : Tree} (ok : b.valid k t=true) :
    Hit c d (value (m::xs)) := by
  simp only [Box.valid,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  have g := f.frame ok.1
  rcases ok.2 with bad|⟨⟨⟨l,h⟩,cols⟩,test⟩
  · have := g.lower; have := g.upper; omega
  exact g.hit l h cols test

theorem Input.segmentHit (f : Input c d m xs) {u v l h : Nat}
    (lo : u≤d) (hi : d≤v) (left : l≤c.log2) (right : c.log2<h)
    (cert : Certified u v l h) : Hit c d (value (m::xs)) := by
  obtain ⟨es,ok⟩ := cert
  induction es generalizing l with
  | nil => simp only [segment,Nat.beq_eq] at ok; omega
  | cons e es ih =>
    obtain ⟨box,k,t⟩ := e
    simp only [segment,Bool.and_eq_true,Nat.beq_eq] at ok
    obtain ⟨⟨⟨⟨a,b⟩,e⟩,valid⟩,tail⟩ := ok
    by_cases l : c.log2<box.h
    · exact Fits.valid (show Fits box c d m xs from ⟨f,by omega,l,by omega,by omega⟩) valid
    exact ih (by omega) tail

end DoubleFactorial.Odd.Cover

namespace DoubleFactorial.Odd.Cover

def Band (u v l h : Nat) := ∀ {c d m xs}, Input c d m xs →
  u≤d → d≤v → l≤Nat.log2 c → Nat.log2 c<h → Hit c d (value (m::xs))

theorem checked {u v l h : Nat} {es : List Entry} (ok : segment u v h l es=true) :
    Band u v l h :=
  fun f lo hi a b => f.segmentHit lo hi a b ⟨es,ok⟩

theorem Band.join {u v l k h : Nat} (a : Band u v l k) (b : Band u v k h) :
    Band u v l h := by
  intro c d m xs f lo hi x y
  by_cases p : c.log2<k
  · exact a f lo hi x p
  exact b f lo hi (by omega) y

theorem Band.extend {u v w l h : Nat} (a : Band u v l h) (b : Band (v+1) w l h) :
    Band u w l h := by
  intro c d m xs f lo hi x y
  by_cases p : d≤v
  · exact a f lo p x y
  exact b f (by omega) hi x y

end DoubleFactorial.Odd.Cover
