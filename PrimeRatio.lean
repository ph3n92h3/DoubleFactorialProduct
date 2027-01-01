import PrimeQuotient

namespace DoubleFactorial.Odd.Primorial

private def strip (x : Nat) (l : List Nat) := (l.map (fun i => x+i)).prod

private theorem stripAppend (x : Nat) (l r : List Nat) :
    strip x (l++r)=strip x l*strip x r := by
  simp only [strip,List.map_append,List.prod_append]

private theorem perm {l r : List Nat} (h : List.Perm l r) (x : Nat) :
    strip x l=strip x r := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [strip,List.map_cons,List.prod_cons] at *; rw [ih]
  | swap a b l => simp only [strip,List.map_cons,List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

private def below : List Nat → List Nat → Bool
  | [],[] => true
  | a::as,b::bs => Nat.ble a b && below as bs
  | _,_ => false

private theorem mono {l r : List Nat} (h : below l r=true) (x : Nat) :
    strip x l ≤ strip x r := by
  induction l generalizing r with
  | nil => cases r with
    | nil => exact Nat.le_refl _
    | cons => contradiction
  | cons a as ih =>
    cases r with
    | nil => contradiction
    | cons b bs =>
      rw [below,Bool.and_eq_true,Nat.ble_eq] at h
      exact Nat.mul_le_mul (Nat.add_le_add_left h.1 x) (ih h.2)

private def strand (d n : Nat) := List.range' d n d

private theorem scale (x d n : Nat) :
    strip (d*x) (strand d n)=d^n*strip x (strand 1 n) := by
  induction n with
  | zero => simp [strip,strand]
  | succ n ih =>
    unfold strand at *
    rw [List.range'_concat,stripAppend,ih,List.range'_1_concat,stripAppend,Nat.pow_succ]
    simp only [strip,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
    rw [show d*x+(d+d*n)=d*(x+(1+n)) by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]]
    ac_rfl

private theorem stepFact (x n : Nat) :
    fact (x+n)=fact x * strip x (strand 1 n) := by
  induction n with
  | zero => simp [strip,strand]
  | succ n ih =>
    unfold strand at *
    rw [← Nat.add_assoc,fact,ih,List.range'_1_concat,stripAppend]
    simp only [strip,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
    rw [show x+(1+n)=x+n+1 by omega]
    ac_rfl

private def sorted : List Nat := [2,3,4,5,6,6,8,9,10,10,12,12,14,15,15,16,18,18,20,20,21,22,24,24,25,26,27,28,30,30,30]

private theorem rearrange (k : Nat) :
    30*(strip (30*k) (strand 1 30)*(k+1)) ≤
      (30*2^40)*(strip (15*k) (strand 1 15)*strip (10*k) (strand 1 10)*strip (6*k) (strand 1 6)) := by
  have h := mono (l:=strand 1 30++[30]) (r:=sorted) (by decide +kernel) (30*k)
  have ord : List.Perm sorted (strand 2 15 ++ strand 3 10 ++ strand 5 6) := by decide +kernel
  rw [stripAppend,perm ord,stripAppend,stripAppend] at h
  have s (d n : Nat) (id : 30=d*n) :
      strip (30*k) (strand d n)=d^n*strip (n*k) (strand 1 n) := by
    rw [id,Nat.mul_assoc,scale]
  rw [s 2 15 rfl,s 3 10 rfl,s 5 6 rfl,show strip (30*k) [30]=30*(k+1) by
    simp [strip,Nat.mul_succ]] at h
  rw [Nat.mul_left_comm _ 30] at h
  apply Nat.le_trans h
  apply Nat.le_trans _ (Nat.mul_le_mul_right _
    (by decide +kernel : 2^15*3^10*5^6≤30*2^40))
  exact Nat.le_of_eq (by ac_rfl)

private theorem numStep (k : Nat) :
    num (30*(k+1))=num (30*k)*(strip (30*k) (strand 1 30)*(k+1)) := by
  unfold num
  rw [Nat.mul_div_cancel_left _ (by decide : 0<30),Nat.mul_div_cancel_left _ (by decide : 0<30),
    Nat.mul_succ,stepFact (30*k) 30,show fact (k+1)=(k+1)*fact k from rfl,
    Nat.mul_comm (k+1) (fact k)]
  exact Nat.mul_mul_mul_comm ..

private theorem denStep (k : Nat) :
    den (30*(k+1))=den (30*k)*(strip (15*k) (strand 1 15)*strip (10*k) (strand 1 10)*
        strip (6*k) (strand 1 6)) := by
  have e (j : Nat) : den (30*j)=fact (15*j)*fact (10*j)*fact (6*j) := by
    unfold den
    rw [show 30*j/2=15*j by omega,show 30*j/3=10*j by omega,show 30*j/5=6*j by omega]
  rw [e,e,Nat.mul_succ 15,Nat.mul_succ 10,Nat.mul_succ 6,
    stepFact (15*k) 15,stepFact (10*k) 10,stepFact (6*k) 6]
  ac_rfl

theorem ratio (k : Nat) : num (30*k)≤den (30*k)*2^(40*k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h := rearrange k
    rw [Nat.mul_assoc 30 (2^40)] at h
    have t := Nat.le_of_mul_le_mul_left h (by decide : 0<30)
    rw [numStep,denStep,Nat.mul_succ 40,Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul ih t)
    exact Nat.le_of_eq (by ac_rfl)

end DoubleFactorial.Odd.Primorial
#print axioms DoubleFactorial.Odd.Primorial.ratio
