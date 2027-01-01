import OddCharge

namespace DoubleFactorial.Odd.Cycle

private theorem scaleEnough {N q : Nat} (p : 0<q) (l : q≤N) :
    2*N ≤ q*2^(2*widths (N/q)) := by
  have pn : 0<N/q := Nat.div_pos l p
  have h : N/q<2^widths (N/q) :=
    Nat.lt_of_not_ge (fun e => Nat.not_succ_le_self _ ((Nat.le_log2 (by omega)).mpr e))
  have c := (Nat.div_lt_iff_lt_mul p).mp h
  rw [Nat.mul_comm] at c
  have i := Nat.pow_le_pow_right (by decide : 0<2)
    (show widths (N/q)+1≤2*widths (N/q) by unfold widths; omega)
  rw [Nat.pow_succ] at i
  have j := Nat.mul_le_mul_left q i
  rw [← Nat.mul_assoc] at j
  omega

private theorem move {r δ i : Nat} {s : Cell} {c d : Nat}
    (hd : 0<δ) (top : δ≤2*r) (e : s=walk r δ i) (v : Valid r δ s)
    (bound : s.m*c+s.q*d≤2^(2*weight r δ i)) :
    (advance r s).m*(if s.q≤s.m-s.q then c else c+d)+
      (advance r s).q*(if s.q≤s.m-s.q then c+d else c)≤2^(2*weight r δ (i+1)) := by
  have ⟨pq,l,u,_⟩ := v
  rw [weight,← e,Nat.mul_add 2 (weight ..),Nat.pow_add]
  by_cases a : s.q≤s.m-s.q
  · have h : s.m=s.m-s.q+s.q := by omega
    simp only [advance,charge,a,ite_true,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    rw [Nat.mul_add,← Nat.add_assoc,← Nat.add_mul,← h]
    exact bound
  rw [ite_eq_right a,ite_eq_right a,charge,ite_eq_right a]
  have va := (step hd top v).1
  have y := va.2.2.1
  have z := Nat.le_trans va.2.1 y
  have b : s.q*(c+d) ≤ 2^(2*weight r δ i) := by
    rw [Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _) bound
  calc
    _ ≤ 2*r*(c+d)+2*r*(c+d) := Nat.add_le_add (Nat.mul_le_mul_right _ y)
      (Nat.mul_le_mul z (by omega))
    _ = 2*(2*r)*(c+d) := by rw [← Nat.two_mul,← Nat.mul_assoc]
    _ ≤ s.q*2^(2*widths (2*r/s.q))*(c+d) :=
      Nat.mul_le_mul_right _ (scaleEnough pq (by omega))
    _ = s.q*(c+d)*2^(2*widths (2*r/s.q)) := Nat.mul_right_comm ..
    _ ≤ _ := Nat.mul_le_mul_right _ b

/-- A positive Pell unit of logarithmic height at most 4N times the bit
    length of N, where N is twice the integer part of the square root. -/
theorem weightedUnit {D r δ : Nat} (eq : D=r*r+δ) (md : D%4=3) (free : Free D)
    (hd : 0<δ) (top : δ≤2*r) :
    ∃ s t, 0<t ∧ Units.UnitEq D s t ∧ s≤2^(4*(2*r)*widths (2*r)) := by
  obtain ⟨n,pn,h,b⟩ := cheapReturn eq md free hd top
  obtain ⟨c,d,v,_,bound,pos⟩ := tracked hd top
    (fun i s c d => s.m*c+s.q*d≤2^(2*weight r δ i)) (by simp [walk,weight])
    (fun _ _ _ _ => move hd top) n
  rw [h] at v bound pos
  have pc := pos pn (by simp [walk])
  refine ⟨r*c+d,c,pc,normUnit md eq v,?_⟩
  simp only [walk,Nat.one_mul] at bound
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0<2)
    (show 2*weight r δ n≤4*(2*r)*widths (2*r) by
      unfold allowance at b
      rw [Nat.mul_comm (widths _),Nat.mul_assoc 2 (2*r)] at b
      grind))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right c (by omega : r≤2*r)) _) bound

end DoubleFactorial.Odd.Cycle
#print axioms DoubleFactorial.Odd.Cycle.weightedUnit
