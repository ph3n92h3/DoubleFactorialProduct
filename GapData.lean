import Init

namespace OddGap

abbrev Term := Nat × Nat × Nat

def modulus : List Term → Nat
  | [] => 1
  | u :: t => Nat.mul u.1 (modulus t)

def plus (M : Nat) : List Term → Nat
  | [] => 0
  | u :: t => Nat.add (Nat.mul (Nat.div M u.1) u.2.1) (plus M t)

def minus (M : Nat) : List Term → Nat
  | [] => 0
  | u :: t => Nat.add (Nat.mul (Nat.div M u.1) u.2.2) (minus M t)

def check (H D q a : Nat) (xs : List Term) : Bool :=
  let M := q * modulus xs
  let P := plus M xs
  let N := minus M xs
  Nat.beq (a%2) 1 &&
  Nat.beq (((a+N)*q)%M) ((P*q)%M) &&
  Nat.ble (a * 2^H + 2*((D-1)*(P+N))+1) M

structure Data where
  H : Nat
  D : Nat
  q : Nat
  a : Nat
  terms : List Term

def Data.valid (d : Data) := check d.H d.D d.q d.a d.terms
end OddGap
