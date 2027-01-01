import OddQuadratic
import OddLocal

namespace DoubleFactorial.Odd.Uniform
open Cycle Units Rank

theorem peeler {D y w : Nat} (pw : 0<w) (eq : w=D*(y*y)) :
    ∃ E z, E≤D ∧ 0<E ∧ 0<z ∧ w=E*(z*z) ∧ Free E := by
  have pd : 0<D := by
    apply Nat.pos_of_ne_zero
    intro e; rw [e,Nat.zero_mul] at eq; omega
  have py : 0<y := by
    apply Nat.pos_of_ne_zero
    intro e; rw [e,Nat.zero_mul,Nat.mul_zero] at eq; omega
  obtain ⟨E,t,pe,pt,d,f⟩ := squarePart D pd
  refine ⟨E,t*y,?_,pe,Nat.mul_pos pt py,?_,f⟩
  · rw [d]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos pt pt)
  rw [eq,d,Nat.mul_mul_mul_comm t y, Nat.mul_assoc]

/-- At the position selected by the 3-adic valuation, the following bound
    is independent of the Pell index and the chosen square representative. -/
theorem nearQuadratic {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (large : d=2 ∨ 65536≤m) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ D y, (b+2*i)*(b+2*i+2)=D*(y*y) →
      m*m < (1200*widths m)*(1200*widths m)*D := by
  obtain ⟨i,lo,hi,key⟩ := commonPair rep
  refine ⟨i,lo,hi,?_⟩
  intro D y eq
  have ob := rep.2.1
  have pw := Nat.mul_pos (show 0<b+2*i by omega) (show 0<b+2*i+2 by omega)
  obtain ⟨E,z,ed,pe,pz,e,f⟩ := peeler pw eq
  have u : UnitEq E (b+2*i+1) z := by unfold UnitEq; grind
  have modE := classMod (by omega) u
  obtain ⟨r,δ,pr,hd,top,a⟩ := splitRoot modE
  let N := 2*r
  have lb : 2≤N := by unfold N; omega
  obtain ⟨s,t,pt,g,h⟩ := weightedUnit a modE f hd top
  have small : SmallClass ((b+2*i)*(b+2*i+2)) (4*N*widths N) :=
    ⟨E,z,s,t,pe,pz,pt,e,g,Nat.le_trans h (Nat.pow_le_pow_left (by decide) _)⟩
  have bd := (key _ small).1
  have cap : m≤6*total 3 (m::xs)+1 := by
    have := Mass.index rep.2.2.2.2.1.2.1
    rw [total]; omega
  have l : m≤600*N*widths m := by
    have ab : N≤N*widths m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [Nat.mul_assoc]
    by_cases le : N≤m
    · have j := Nat.mul_le_mul_left N (widthMono (by omega) le)
      unfold limit at bd
      rw [Nat.mul_assoc] at bd
      rcases large with h|h
      · rw [h] at bd; omega
      have sh := (shortBlock rep h).1
      have high : 16≤m.log2 := (Nat.le_log2 (by omega)).mpr h
      have ge := Nat.mul_le_mul_left N (show 17≤widths m from Nat.succ_le_succ high)
      omega
    omega
  have low : m≤1200*widths m*r := by
    unfold N at l
    rw [← Nat.mul_assoc,show 600*2=1200 by decide,Nat.mul_right_comm] at l
    exact l
  have s := Nat.mul_le_mul low low
  rw [Nat.mul_mul_mul_comm] at s
  have pos : 0<1200*widths m := Nat.mul_pos (by decide) (Nat.succ_pos _)
  exact Nat.lt_of_le_of_lt s (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos pos pos))

theorem nearPair {b m D y : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (eq : value (m::xs)=D*(y*y)) :
    m*m < (1200*widths m)*(1200*widths m)*D := by
  obtain ⟨i,l,u,h⟩ := nearQuadratic rep (.inl rfl)
  rw [show i=1 by omega] at h
  apply h D y
  rw [←eq,←rep.2.2.2.2.2,block,block,block,Nat.mul_comm]
  simp only [Nat.mul_one]

end DoubleFactorial.Odd.Uniform

namespace DoubleFactorial.Odd.Lucas
open Uniform Cycle

theorem quadraticTest {b m D y : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (dv : df 13 ∣ value (m::xs))
    (eq : value (m::xs)=D*(y*y)) (free : Free D) (low : 1296*D≤m*m) :
    (EvenAt (b+2) (m::xs) ∧ EvenAt (b+4) (m::xs)) ∧
      ∀ h, OddMass h (m::xs) → h^3<value (m::xs) :=
  simultaneous rep dv eq (fun one => Nat.not_le_of_lt (quadraticPair rep one free) low)

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Uniform.nearQuadratic
#print axioms DoubleFactorial.Odd.Uniform.nearPair
#print axioms DoubleFactorial.Odd.Lucas.quadraticTest
