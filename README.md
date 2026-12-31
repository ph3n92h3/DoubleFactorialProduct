# Products of double factorials

[Odd products (PDF)](paper/odd.pdf) · [LaTeX](paper/odd.tex) · [Lean equivalences](AllSolutions.lean) · [Remaining inputs](OddClassification.lean)

## Structural proof in Lean 4

[English note (PDF)](paper/structure.pdf) · [LaTeX](paper/structure.tex) · [Remaining cases](OddThirteen.lean)

For odd indices write $c!!=b!!W$, with $b$ the largest index on the right and $W$ the product of the remaining nonunit factors. Set $d=(c-b)/2$. The following results use no search over endpoints, factor lists or residue tables. The proofs use induction, divisibility, and fixed congruences that certify multiplicative orders.

* [`Odd.primePowerIff`](OddStructure.lean) proves $p^k\mid W\iff(p!!)^k\mid W$ for any odd prime $p$ whenever $W^e$ is a product of odd double factorials and $e>0$. The proof uses [a comparison of Legendre sums](OddRank.lean) and [exact valuations](OddValuation.lean). There is no restriction on the indices relative to $p$.
* [`Odd.allAwayThirteen`](OddThirteen.lean) gives both directions of the classification when $13\nmid W$, equivalently when every residual index is at most 11. Both endpoints and all multiplicities are unrestricted. For $11\mid W$ the [two-term proof](OddFour.lean) combines quadratic characters with Pell descent. The [longer-block proof](OddWindow.lean) locates the factors of 5, 7 and 11 in three consecutive terms.
* [`Odd.classifyPrimePowerPair`](OddPair.lean) proves that at $d=2$, if either $c$ or $c-2$ is a prime power, the sole representation is $25\cdot27=(5!!)^2 3!!$. Thus [`Odd.noSinglePair`](OddPair.lean) excludes the two-factor equation in this case. For general $d\ge2$, [`Odd.primePowerBase`](OddPair.lean) forces $p\le4d$ for any block term $p^k$.
* [`Odd.noSquare1155`](OddPell.lean) excludes $W=1155t^2$ whenever $d=2$ and $11!!\mid W$, with arbitrary prime divisors of $t$.
* [`Odd.Four.noWindow25`](OddThirteen.lean) shows that a triple of consecutive odd terms starting at 9 or above that contains a multiple of 25 cannot have all its primes in $\{3,5,7,11\}$. This local result applies even when the other terms contain larger primes.

**The unrestricted classification remains open in this proof.** [`Odd.remainingThirteen`](OddThirteen.lean) gives the exact remaining implication. A further non-recurrence solution must have $13!!\mid W$. For a pair both terms must have at least two distinct prime divisors and $W$ must lie outside the square class of 1155. For longer blocks every prime-power term must satisfy the bound above.

### Uniform restrictions for arbitrary prime support

[English note (PDF)](paper/uniform.pdf) · [LaTeX](paper/uniform.tex) · [Pell lifting](OddUnits.lean) · [Descent](OddDescent.lean)

For $d\ge2$ let $a_i=b+2i$, $w_i=a_i a_{i+1}$ and $x_i=a_i+1$. The following theorems in `DoubleFactorial.Odd.Uniform` use no upper cutoff for the indices and no table of candidates.

* [`sharedRestriction`](OddIndex.lean) chooses one adjacent pair for all odd prime powers $p^k\mid W$. If $x_i$ is the first coordinate of the $n$th power of a positive Pell solution with first coordinate $u>1$, then $nd\le6L(34+2d)$ and $3^{k(p-1)}\le u^{6(34+2d)}$, where $3^L\ge u_1$.
* [`pairCompanion`](OddCompanion.lean) shows that for $d=2$ and $W=Dy^2$, every positive solution of $s^2-Dt^2=1$ satisfies $\gcd(s,p!!)=1$ for every odd prime $p\mid W$. [`pairBound`](OddUniform.lean) gives an explicit bound on $W$ in terms of any such $s$.
* [`boundedClasses`](OddClasses.lean) bounds $W$ uniformly over all lengths when the squarefree parts of the adjacent products stay bounded. [`largeOddOrder`](OddEscape.lean) shows that in any unbounded family, primes occurring to odd order in adjacent products must be unbounded as well. Their even-order prime factors are unrestricted.

### Moving square classes at index one

[English note (PDF)](paper/moving.pdf) · [LaTeX](paper/moving.tex) · [Reversible walk](OddCycle.lean) · [Pell height](OddContinuant.lean)

Here $m=u_1$ is the greatest residual index. For a chosen $D$ with $w_i=Dy^2$, index one means that $y$ is the least positive second coordinate of a Pell solution. The squarefree choice of $D$ gives the strongest restrictions. Without the minimality requirement, the original expansion predicate always allows index one.

* [Theorems noFirstPower and superlinear](OddFundamental.lean) use a positive Pell solution of height at most $3^{2D}/2$ for every $D\equiv3\pmod4$. At $d=2$ and index one, $3^a+2k\le m+2$ implies $ak<4D$. In particular $m\ge2\cdot3^{16A}$ forces $D>Am$ for every nonnegative integer $A$.
* [Theorem twoLarge](OddMoving.lean) takes $A=(2L+1)!!$ in this last implication. If $D$ is squarefree, at least two distinct primes above $L$ occur to odd order in $W$. [Theorem movingAll](OddMoving.lean) proves $dD>Am$ whenever $m\ge2\cdot3^{16(A+1)A}$ and any adjacent centre has index one for $D$.
* [Theorem effectiveBound](OddFundamental.lean) gives $v_3(W)\le26K+14$ whenever all adjacent squarefree parts are at most $K$, independently of the indices of the Pell solutions.
* [Theorem jointWitness](OddJoint.lean) gives the lower bounds for general indices with $Dn$ in place of $D$. The same squarefree coefficient and odd index satisfy $n\le114L$ for $m\le3^L$.
* [Theorems noSmallUnit and noShortDivision](OddRadical.lean) use the squarefree bound $D\le4^m$ at $d=2$. When $W\ge4^{2mA}$, a positive Pell solution with first coordinate at most $D^A$ excludes index one. In particular $W\ge4^{4m}$ excludes index one if $D=r^2+\delta$ with $r,\delta>0$ and $\delta\mid2r$.
* [Theorem highBoth](OddRadical.lean) holds for every index at $d=2$. If $W\ge4^{2m(k+1)}$, each term is divisible by a prime power $p^{k+1}$. The prime may depend on the term.

The case of larger squarefree parts remains unresolved. These bounds do not exclude the entire $13!!\mid W$ branch.

To check the structural arguments, including the uniform results, run the following commands from this directory.

```sh
lake build OddRadical
lake env leanchecker --fresh -v OddRadical
```

## Odd products with repetitions

Delete unit factors, retain repetitions and order the indices as $b\ge u_1\ge\cdots\ge u_s\ge3$ with $s\ge1$. Write $m=u_1$. If all indices are odd, the recurrence family has $c=b+2=\prod_i u_i!!$. The proposed unique exception is

$$27!!=23!!(5!!)^2 3!!.$$

The [English manuscript](paper/odd.pdf) gives a computer-assisted deduction for unrestricted indices using two spectral inequalities from [Ju's preprint](https://hexagonmath.org/pdf/2612.05363v1). Section 2 states the exact external input. The row comparison in [audit_ju.py](multi/audit_ju.py) checks the numerical coefficients against [level.inc](https://github.com/fbhou/abc-five-halves/blob/main/source/level.inc). It does not prove the spectral inequalities.

**Lean verification is partial.** The default build uses Lean 4.34.1 and the core library. The following results have no analytic or computational hypotheses.

| Theorem in `DoubleFactorial` | Scope |
|---|---|
| [`Odd.classifySmall`](OddSmall.lean) | Odd non-recurrence classification for every $c<65536$, with no bound on the number of factors. |
| [`Odd.classifySmooth`](OddSmooth.lean) | The same conclusion for $m\le5$, with arbitrary $b,c$ and multiplicities. |
| [`Odd.allSmallOrSmooth`](AllSolutions.lean) | Both directions, including the recurrence family, in the union of these cases. |
| [`Odd.slot`](OddSlots.lean) | A prime power left after the factorial correction divides an individual block term. |
| [`Odd.coveredImpossible`](OddClassification.lean) | Any large representation meeting a listed row leads to a contradiction. The kernel checks all 3,079 gap rows and 1,735 direct CRT rows. |
| [`twoSmall`](AllSolutions.lean) | Both directions for $0\le a\le b$ with $a\le256$, including the two unit indices and both parities. |

The unrestricted theorem [`Odd.allConditional`](AllSolutions.lean) takes two arguments which are still unproved in Lean.

1. [`AnalyticEstimate`](OddClassification.lean) supplies the bounds on $m,d,\lfloor\log_2 c\rfloor$ and the [height-dependent lower bounds](OddFloors.lean) on $m$ for $c\ge65536$, $m\ge7$.
2. [`TableCoverage`](OddClassification.lean) puts every residual product meeting the numerical bounds into a checked row. This is a finite implication about sizes and prime powers. It does not assume equality with a consecutive block.

The corresponding [`twoConditional`](AllSolutions.lean) also takes the ordinary factorial theorem `HickersonBound`. None of these arguments is declared as an axiom. An axiom report for a theorem with arguments does not certify the arguments.

The optional `lake build CoverCheck` target develops arithmetic and checks for the table approach. [`multi/logs.py`](multi/logs.py) generates its logarithm data. These modules do not prove `TableCoverage` and are independent of the structural proof.

### Reproduction

Run from this directory. The first Python check replays the manuscript computation. The second reads back the checked-in Lean moduli, verifies their presence in the ledgers, and checks the coverage calculations outside Lean. The low pair intervals are subdivided further by the 5-adic order for the Lean version, accounting for the different row counts.

```sh
lake build
lake env leanchecker -v AllSolutions OddClassification
python multi/check.py
python multi/audit_tables.py
python multi/audit_ju.py path/to/level.inc
```

The last command needs the external table linked above. The first four work offline. The expected Python output includes 647 file intervals, 3,079 gap certificates, 1,387 direct searches and 940,087 endpoint tests with repetitions. The sole output tuple is `(27, (23, 5, 5, 3))`.

PowerShell users can run `./verify-odd.ps1` for the build and both integer audits. Add `-Replay` to replay all declarations imported by `AllSolutions` in a fresh environment. Add `-LevelTable path/to/level.inc` to include the external coefficient check.

The Lean inputs are already included. To regenerate them use `python multi/small.py`, `python multi/emit.py`, `python multi/direct.py` and `python multi/floors.py`, then rebuild and repeat the audits. The optional search programs [find.py](multi/find.py), [boxes.py](multi/boxes.py) and [make.py](multi/make.py) use python-flint and gmpy2. Neither package is needed for verification. Compile the second manuscript with `tectonic paper/odd.tex`.

## Two factors

[English manuscript (PDF)](paper/product.pdf) · [LaTeX](paper/product.tex) · [Lean statements](Solution.lean)

For positive integers with $a\le b$, the complete list of solutions to $c!!=a!!b!!$ is

- $(1,n,n)$ for $n\ge1$,
- $(r,r!!-2,r!!)$ for $r\ge4$.

Swap the first two entries to recover all ordered triples. If zero is allowed, $0!!=1!!=1$ permits replacing any entry 1 by 0 independently. No further solutions arise.

### Computer-assisted proof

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

### Lean 4 verification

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
