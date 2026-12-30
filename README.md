# A double factorial as a product of two double factorials

[English manuscript (PDF)](paper/product.pdf) · [LaTeX](paper/product.tex) · [Lean statements](Solution.lean)

For positive integers with $a\le b$, the complete list of solutions to $c!!=a!!b!!$ is

- $(1,n,n)$ for $n\ge1$,
- $(r,r!!-2,r!!)$ for $r\ge4$.

Swap the first two entries to recover all ordered triples. If zero is allowed, $0!!=1!!=1$ permits replacing any entry 1 by 0 independently. No further solutions arise.

## Computer-assisted proof

The manuscript uses [Xiao’s revised paper](../hickerson-lean/paper/revised/hickerson.tex) and the valuation method in [Banthia’s classification](../power-factorials/paper/classification.tex). For odd indices the main extra estimate comes from applying a height inequality to $(x-2)(x+2)$ and $x^2$. This makes the search finite in the smaller index, independently of the size of $c$.

The lower and upper estimates contradict each other for all odd $a\ge128000000$ if $d=2$, and for all odd $a\ge8000000$ if $d\ge3$. The length estimate then leaves $d\le32$ in the latter case. These bounds are consequences of the equation. All residue classes for the larger factor are covered, regardless of its size.

Run `python constants.py` to check the margins in the analytic inequalities with rational arithmetic. From this directory, use PowerShell 7 to run the integer checks in [Sieve.cs](Sieve.cs).

```powershell
pwsh -NoProfile -File verify.ps1
```

Expected output:

```text
a<1000, d>=33, survivors=0
d=2, a<128000000, 32 primes [128000003,128000669], survivors=0
modular survivor a=13 d=5
d=3..32, a<8000000, 48 primes [8000009,8000683], rejected by size=1, survivors=0
```

The length is $d=(c-b)/2$. Each worker intersects necessary conditions for its own moduli, then the program intersects the workers' results. For $d=2$ it uses the image of $y^2-1$. For $3\le d\le32$ bit $d-2$ records whether the target belongs to the image of a length-$d$ product modulo every prime tried. Residue products are below $130000000^2+64\cdot130000000$, within signed 64-bit range. The short-index and final size checks use arbitrary-precision integers. The only modular survivor has $13!!=7\cdot9\cdot11\cdot13\cdot15<13^5$, contradicting the ordering.

## Lean 4 verification

The default build uses Lean 4.34.1 with no additional packages.

```sh
lake build
lake env leanchecker -v Bounded
lake env leanchecker -v Solution
```

| File | Result checked by Lean |
|---|---|
| [Reduction.lean](Reduction.lean) | Mixed parity is impossible. Full classification is equivalent to excluding even and odd blocks of length at least two. |
| [Certificate.lean](Certificate.lean) | A list of strict integer inequalities excludes all starting points and lengths for one smaller index. |
| [Bounded.lean](Bounded.lean) | **Unconditional** classification for $2\le a\le256$, $a\le b$, without any upper bound on $b,c$. |
| [Even.lean](Even.lean) | $d<\lfloor a/2\rfloor$ for all nonunit ordered solutions. The even case reduces to the ordinary factorial bound. |
| [Solution.lean](Solution.lean) | Modular reduction and the precise implications needed for the full result. |

For each smaller index the witnesses bracket $a!!$ strictly between consecutive values of the increasing block product in $b$. The last inequality at $b=a$ excludes all longer blocks. The optional command `python generate.py` regenerates the witnesses. Lean checks them with `decide +kernel`, independently of Python.

**Formalization status.** The unrestricted Lean theorem `conditionalClassification` takes three explicit inputs. Its axiom report does not discharge those inputs. The ordinary factorial result is [Hickerson.Final.maximal_solution](../hickerson-lean/proof/formal/upstream/Hickerson/Final.lean). The [optional adapter](upstream/HickersonBridge.lean) requires a [separate upstream build](../hickerson-lean/proof/README.md) and has not been compiled here. The odd height and length estimates (`OddCutoff`) and the full modular exclusion (`ModularExclusion`) remain outside Lean. The C# output is not imported as a Lean axiom.

Compile the manuscript with `tectonic paper/product.tex`.
