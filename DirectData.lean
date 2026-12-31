import OddSieve

namespace DoubleFactorial.Odd

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

def screen (w z : Nat) : Bool :=
  let a := df z
  let q := w / Nat.gcd w (a^8)
  Nat.ble 2 q && Nat.beq (Nat.gcd q a) 1 && !(Nat.beq (w % df (z+2)) 0)

def reject (c d : Nat) : Bool :=
  let w := ending c d
  screen w 255 || screen w 63 || screen w 31 || screen w 15 || screen w 7 ||
    screen w 3 || screen w 127 || screen w 511

abbrev Step := Nat × Nat
structure Direct where
  lo : Nat
  hi : Nat
  d : Nat
  steps : List Step

def extend (M r q a j : Nat) := r + M * (((2*j + q - r%q)*a)%q)

def visit (t : Direct) (M r : Nat) : List Step → Bool
  | [] => allBelow (fun i =>
      let c := r + M*i
      Nat.ble (c+1) t.lo || Nat.ble t.hi c || reject c t.d) ((t.hi-1)/M+1)
  | (q,a)::xs =>
    Nat.ble 1 q && Nat.beq (Nat.gcd M q) 1 &&
    allBelow (fun j =>
      let s := extend M r q a j
      Nat.beq (s%q) ((2*j)%q) && Nat.beq (s%M) r && Nat.ble (s+1) (M*q) &&
        (Nat.ble t.hi s || visit t (M*q) s xs)) t.d

def Direct.valid (t : Direct) : Bool := visit t 2 1 t.steps

end DoubleFactorial.Odd
