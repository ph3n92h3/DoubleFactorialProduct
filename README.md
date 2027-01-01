# Products of double factorials

[Odd products (PDF)](paper/odd.pdf) · [LaTeX](paper/odd.tex) · [Lean classification](CertifiedSolutions.lean) · [Pell and squarefree bounds](paper/lucas.pdf)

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

### Prime divisors of the index and a uniform squarefree bound

[English note (PDF)](paper/lucas.pdf) · [LaTeX](paper/lucas.tex) · [Pell period](OddPeriod.lean) · [Main bounds](OddGrowth.lean)

* [Lucas.blockTest](OddPrimitive.lean) proves a prime-index divisor theorem for every adjacent pair. Each prime $p$ dividing the index forces a new odd prime $q$ with $q\equiv\pm1\pmod p$, $2p\le q+1$ and positive even order in that pair. There is a witness at each endpoint if $p\ge5$. For $d=2$, $13!!\mid W$, [Lucas.pairBoth](OddBoth.lean) gives both witnesses even at $p=3$. The proofs of the [rank](OddLucas.lean) and [congruence](OddFrobenius.lean) are elementary.
* At $d=2$, take $h\mid W$ containing only primes $q\ge5$ with $v_q(W)$ odd. The full powers of all such primes may be included. [Lucas.largeMassFirst](OddMassSplit.lean) proves that $h^3\ge W$ forces index one. [Lucas.blockMass](OddLocal.lean) applies the test to any adjacent pair when all primes of $h$ are at least $d$.
* [Cycle.shortPeriod](OddPeriod.lean) counts solutions of a quadratic congruence by their differences. For $D\equiv3\bmod4$ and $4D\le L^8$, it gives a Pell unit of first coordinate at most $3^{4L^7}$. [Mass.savingList](OddSaving.lean) and [Uniform.shortBlock](OddShort.lean) give $2^{v_3(W)}W^2\le m^{4v_3(W)}$, $12d\le m$ and $d\le8(\lfloor\log_2 m\rfloor+1)$ for $m\ge65536$, independently of any analytic estimate.
* [Uniform.growthWitness](OddGrowth.lean) proves that some adjacent pair satisfies $m^8<C_dD^7$ for **every** representation $w_i=Dy^2$, where $C_2=289^8\cdot1024^7$ and $C_d=578^8\cdot1024^7$ for $d\ge3$. All Pell indices are included. In particular, $D\le Am$ is impossible once $m\ge C_d A^7$. [Odd.twoLargeAll](OddLocal.lean) forces two distinct odd-order primes above $H$ in a common pair when $m\ge C_d(4^H)^7$.

### Quadratic bounds for the moving square class

Write $L(x)=\lfloor\log_2 x\rfloor+1$ and $N=2\lfloor\sqrt D\rfloor$. These results use no numerical table and no spectral input.

* [OddRootCell](OddRootCell.lean) and [OddHyperbola](OddHyperbola.lean) encode each continued-fraction state by a positive triple $A,B,C$ with $ABC\le N$. For squarefree $D\equiv3\bmod4$ the period is at most $NL(N)^2$.
* [OddCharge](OddCharge.lean) counts only the reciprocal steps with their logarithmic weights. [Cycle.weightedUnit](OddWeighted.lean) constructs a positive Pell solution of height at most $2^{4NL(N)}$.
* At fundamental index one for squarefree $D$, [quadraticPair and quadraticWindow](OddQuadratic.lean) give $m^2<1296D$ for $d=2$ and $m^2<(18d+4)^2D$ for any adjacent centre in a longer block.
* For $d=2$ or $m\ge65536$, [Uniform.nearQuadratic](OddNear.lean) chooses one pair for all representations $w_i=Dy^2$, with $m^2<(1200L(m))^2D$ at every index. The same module proves that for $d=2$ and $13!!\mid W$, a squarefree $D\le m^2/1296$ forces even orders at both endpoints and the simultaneous odd-order mass restriction.

### Divisors of the index

[Lucas.descend](OddRough.lean) transports all prime powers through any divisor $r>1$ of a Pell index if their primes cannot occur in the corresponding Lucas factors. In particular this holds for all odd primes up to $P$ when every prime divisor of $r$ exceeds $P$.

* For odd $P\ge3$, [roughPair](OddRoughBlock.lean) gives $(P!!)^{2r}<m^{3P}$. For general $d$ there is a position, fixed once $P$ is given, at which $(P!!)^r<m^{3P}$ for all expansions and all such $r$. The [valuation comparison](OddPacking.lean) is uniform in the number of factors.
* [primePowerBound](OddIndexSupport.lean) yields $((p-1)/2)^{p^k}<m^6$ for $p^k\mid n$, $p\ge5$ prime and $k\ge1$ at $d=2$. At any length, if $P!!\ge m^3$, one position has no prime factor above $P$ in any Pell index. The theorem `Lucas.jointPrime` ties the endpoint tests and the bound on the entire product outside the allowed residue classes to the same prime.

### Full indices and square classes

[Prime powers](OddPrimeLayer.lean) and [mixed indices](OddMixed.lean) give primitive divisors at the full index. For the following absolute bounds the core library takes a distance-two estimate as input. [PairBridge](upstream/PairBridge.lean) supplies its proof independently of the factorial classification and the endpoint tables.

* Choose one adjacent product $w_i=(b+2i)(b+2i+2)$ containing $3^{\max(0,v_3(W)-\lfloor(d-1)/2\rfloor)}$. Every Pell expansion at its centre satisfies $n=3^a r$ with $r=1$ or $r$ prime in $[5,25)$. [OddThreePart](OddThreePart.lean) proves this by preserving the power of three through descent. [OddIndexCap](OddIndexCap.lean) lifts to the cubic predecessor and uses coprimality to charge one neighbour. Together they give **$n\le69$** at all lengths.
* For $n>1$ the [full-index test](OddFullIndex.lean) gives a prime $q\equiv\pm1\bmod 2n$ at one endpoint, and at both if $n\ne3$ or $13!!\mid w_i$. Its local order $2e$ is positive and even, $(q!!)^{2e}\mid W$, and $v_q(W)=2e$ when $q\ge d$. For $d=2$ and $13!!\mid W$ the two primes are distinct.
* The [indexed inequalities](OddIndexedClass.lean) use the least unit in the squarefree class. For **every** representation $w_i=Dy^2$, [OddClassCap](OddClassCap.lean) and the bridge prove $m^2<2484^2D$ for $d=2$ and $m^2<(1242d+4)^2D$ at the chosen position for any length. If $d=2$, $13!!\mid W$ and $(36B)^2D\le m^2$ with $B\ge1$, both endpoint tests apply at one index $B<n\le69$.
* The [Jacobi tests](upstream/JacobiClass.lean) work also at index one. If $w_i=QE y^2$, $\gcd(Q,E)=1$ and $Q\equiv5\bmod8$, some prime of $E$ must be a quadratic nonresidue modulo a prime of $Q$. If $w_i=Dy^2$ and $Q\mid w_i$ is coprime to $D$ with $Q\equiv5,7\bmod8$, then either $(p/Q)=-1$ for some prime $p\mid D$ or $(-D/q)=-1$ for some prime $q\mid Q$. Here the parentheses denote Jacobi symbols. For example, `noThreeTimes` excludes $D=3P$ for every prime $P\equiv13\bmod24$. These tests use Mathlib's quadratic reciprocity and no spectral input.
* [NormEscape](upstream/NormEscape.lean) excludes an entire family of moving square classes. For $w_i=Dy^2$, suppose $X^2+D S^2=QT^2$ with $Q\equiv5\bmod8$ and $\gcd(D,QT)=\gcd(S,Q)=1$. Some prime of **odd order** in $Q$ must be absent from $w_i$. At $d=2$ this prime exceeds $m$. At every length each prime $q\le m$ with $q\equiv5\bmod8$ selects one position where this norm equation with $Q=q$ is impossible for every $D$.
* [OddNorm](OddNorm.lean) constructs an odd $r<64$ and $T\in\{2,4\}$ by lifting modulo powers of two. For **every** $j\ge0$, the integer $Q_j=(1+D(r+64j)^2)/T^2$ satisfies the norm test. In particular, $d=2$ is impossible if any one of these integers has only primes at most $m$ in its squarefree part. No upper bound on $D$, $j$ or the exponents is used.

### Norm tests with common prime divisors

The [shared-prime argument](upstream/SharedNorm.lean) drops the coprimality of the modulus and the squarefree coefficient in $x^2+D=Qt^2$, $Q\equiv5\bmod8$. Some prime $p$ dividing $Q$ is absent from $w_i=z(z+2)=Dy^2$ and both $-2z$ and $2(z+2)$ are quadratic nonresidues at $p$. This gives the following results with no search, spectral estimate or restriction on the Pell index.

* At $d=2$, **every** decomposition $W=uvy^2$ satisfies $4m<49u+v$ if $uv\equiv3\bmod8$, and $16m<961u+v$ if $uv\equiv7\bmod8$. Neither $u$ nor $v$ needs to be squarefree. In particular $D>m$ for every $W=Dy^2$ with $m\ge65$, so no single prime can be the squarefree part.
* [NormSupport](upstream/NormSupport.lean) shows that for any $R>0$ with $65R\le m$, at least two distinct primes outside the support of $R$ occur to odd order in $W$. In particular $m\ge65\cdot4^H$ forces two such primes above $H$. Taking $R=3$ applies to every remaining two-factor counterexample at length two.
* At arbitrary length, if either inequality fails for a split of $w_i$ in the corresponding residue class, some prime $p\le m$ divides a term at $j$ outside the pair. Both $j-i$ and $1-(j-i)$ are quadratic nonresidues modulo the same $p$. In a triple this forces $p\equiv3\bmod8$ in the remaining term.

[OddFirstResidue](OddFirstResidue.lean) proves a limitation of a purely local approach. Every odd residue class, for every fixed modulus, contains arbitrarily large $z$ such that every Pell expansion at $z+1$ has index one. For any odd $W>1$, taking $z\equiv W\bmod W^2$ gives $z(z+2)=Wk$ with $k>1$ coprime to $W$. The exact orders at **all** primes of $W$ are preserved. For a target containing $m!!$ the extra primes exceed $m$, so these examples do not satisfy the requisite bound on the prime divisors.

Index one and large square classes remain possible under the known restrictions. The [English proof](paper/lucas.tex) gives the arguments in Sections 9–15. The argument has no general upper bound for the prime factors of an auxiliary norm when every split satisfies the size inequalities. To verify the core modules, run

```sh
lake build OddClassCap OddIndexSupport OddNorm OddFirstResidue
lake env leanchecker --fresh -v OddClassCap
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

**Finite coverage is proved.** [CoverSound.lean](CoverSound.lean) gives the semantics of the subdivision, the valuation inequalities and the row lookup. [FullCoverage.lean](FullCoverage.lean) joins 1,412 intervals from [71 generated files](CoverRows/) to prove `Odd.tableCoverage : TableCoverage` with no hypotheses. The kernel checks the numerical inequalities. The generator uses the existing gap and direct ledgers. It does not search for new moduli or extend the numerical cutoffs.

[HeightLength.lean](HeightLength.lean) proves $d\le64$ from $c\ge65536$ and $m<100000$ using integer estimates. [CertifiedSolutions.lean](CertifiedSolutions.lean) uses both proofs. `Odd.noCoveredHeight` excludes every large represented block with $7\le m<100000$ and the stated endpoint bounds. `Odd.remainingGrowth` gives an exact reduction of the unsolved branch, incorporating the structural bounds.

**The two evaluated spectral inequalities remain open.** [Ju.analyticOfRows](upstream/JuFinish.lean) now proves every component of [AnalyticEstimate](OddClassification.lean) from [SpectralRows](upstream/JuDistance.lean) and the checked columns. [HickersonBridge](upstream/HickersonBridge.lean) supplies the ordinary factorial bound. Its theorem `twoOfRows` requires only the checked column comparison and the two spectral inequalities.

[HeightCap](HeightCap.lean) derives $m<100000$ from the distance-two and distance-four bound $C^{100}\le2^{6400}R^{229}$, with $R$ covering all prime divisors of $BC$. It uses the elementary [factorial quotient](PrimeQuotient.lean), its [growth estimate](PrimeRatio.lean), the [prime product bound](PrimeSharp.lean) and the unconditional [length bound](HeightTwice.lean) $d\le2L(m)$ for $m\ge65536$. For the sharper endpoint bounds, [JuPrice](upstream/JuPrice.lean) sums the local costs using [PriceCore](PriceCore.lean). [PriceBands](PriceBands.lean) proves the comparisons with all the [floors](OddFloors.lean) on 200 pair intervals and 174 triple intervals. [PricePlacement](PricePlacement.lean) handles the last pair or triple of a block of any length.

[JuCheck.lean](JuCheck.lean) proves the column comparison for arbitrary orders, including the terminal rule at 120. The optional numerical audit extracts the two rows from the published file with its prescribed SHA-256 digest and verifies them in the kernel. The [author's v1 verification suite](https://github.com/fbhou/abc-five-halves/tree/v1) also passes `verify.py --tables`. [Ju.heightOfRows](upstream/JuHeight.lean) formally derives the real height inequality from the two evaluated row inequalities, including the fees and absent primes. Ju's spectral and local arguments leading to equation (7.1) still require proof for these two v1 rows. In the [v2 Lean interface](https://github.com/fbhou/abc-five-halves/blob/main/lean/SPECTRAL.md) the degree-30 spectral comparison is itself a theorem parameter. The v2 bound for the radical alone does not recover these two weighted inequalities.

### Reproduction

Run from this directory. The first Python check replays the manuscript computation. The second reads back the checked-in Lean moduli, verifies their presence in the ledgers, and checks the coverage calculations outside Lean. The low pair intervals are subdivided further by the 5-adic order for the Lean version, accounting for the different row counts.

```sh
lake build
lake env leanchecker --fresh -v PricePlacement
python multi/check.py
python multi/audit_tables.py
python multi/audit_ju.py path/to/level.inc --lean
```

The last command needs the external table linked above. The first four work offline. The expected Python output includes 647 file intervals, 3,079 gap certificates, 1,387 direct searches and 940,087 endpoint tests with repetitions. The sole output tuple is `(27, (23, 5, 5, 3))`.

PowerShell users can run `./verify-odd.ps1` for the build and both integer audits. Add `-Replay` to replay all declarations imported by `PricePlacement` in a fresh environment. Add `-LevelTable path/to/level.inc` to include the external coefficient check.

The Lean inputs are already included. To regenerate them use `python multi/small.py`, `python multi/emit.py`, `python multi/direct.py`, `python multi/floors.py`, `python multi/logs.py`, `python multi/price.py` and `python multi/coverage.py`, then rebuild and repeat the audits. The optional search programs [find.py](multi/find.py), [boxes.py](multi/boxes.py) and [make.py](multi/make.py) use python-flint and gmpy2. Neither package is needed for verification. Compile the second manuscript with `tectonic paper/odd.tex`.

## Two factors

[English manuscript (PDF)](paper/product.pdf) · [LaTeX](paper/product.tex) · [Lean statements](Solution.lean)

For positive integers with $a\le b$, the proposed complete list of solutions to $c!!=a!!b!!$ is

- $(1,n,n)$ for $n\ge1$,
- $(r,r!!-2,r!!)$ for $r\ge4$.

Swap the first two entries to recover all ordered triples. If zero is allowed, $0!!=1!!=1$ permits replacing any entry 1 by 0 independently. Excluding all further solutions in Lean is still open.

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
| [HickersonBridge.lean](upstream/HickersonBridge.lean) | `twoEven` proves the classification without size restrictions whenever any of $a,b,c$ is even. This uses the separate upstream build. |
| [Even.lean](Even.lean) | $d<\lfloor a/2\rfloor$ for all nonunit ordered solutions. The even case reduces to the ordinary factorial bound. |
| [Solution.lean](Solution.lean) | Modular reduction and the precise implications needed for the full result. |

For each smaller index the witnesses bracket $a!!$ strictly between consecutive values of the increasing block product in $b$. The last inequality at $b=a$ excludes all longer blocks. The optional command `python generate.py` regenerates the witnesses. Lean checks them with `decide +kernel`, independently of Python.

### Upstream verification

The main build uses Lean 4.34.1 and its core library. The separate [factorial adapter](upstream/HickersonAdapter.lean) type-checks against the original definition of Hickerson's set of solutions. The [distance-two adapter](upstream/GainAdapter.lean) deduces the integer inequality $a(a+2)\le2^{128}R^{11}$ from `Hickerson.PairEstimate` for odd $a$ and a common multiple $R$ of the prime divisors. Both adapters have been checked against the pinned Mathlib and the upstream definitions.

[PairBridge](upstream/PairBridge.lean) derives the weighted distance-two estimate from the upstream spectral and local proofs. The [coarse bounds](OddCoarse.lean) are $m<16\cdot3^{32}$ for pairs and $m<16\cdot3^{64}$ at all lengths. These do not supply the sharper height estimate.

**At every length $d\ge2$, some prime divisor of $W$ has order at most four.** Moreover, $p^5\mid W$ for a prime $p$ forces a larger prime $q$ with $1\le v_q(W)\le4$. In particular $(m!!)^5\nmid W$. [DeepAdapter](upstream/DeepAdapter.lean), [OddDeep](OddDeep.lean) and [OddFiveAll](OddFiveAll.lean) prove this with the full weights. The proof checks [six](OddFiveGap.lean) and [nine](OddFiveRelations.lean) congruence identities and finitely many single-factor inequalities. It uses no search over endpoints or factor lists, no classification ledger and no rows from Ju.

[HickersonBridge](upstream/HickersonBridge.lean) applies the ordinary factorial theorem in [Hickerson.Final](../hickerson-lean/proof/formal/upstream/Hickerson/Final.lean). The separate OAI and Hickerson builds are outside the default Lake project. For $a\le b$, `twoResidual` shows that any counterexample has odd indices, $256<a<16\cdot3^{64}$, $c\ge65536$, $13!!\mid a!!$, and $c=b+2d$ with $d\ge2$. At $d=2$ it gives $a<16\cdot3^{32}$. Such a counterexample would violate `Odd.HeightBounds`. This reduction uses the existing small-case proofs and coverage tables.

After [upstream bootstrap](../hickerson-lean/proof/README.md), use the same `HICKERSON_VENDOR` setting for the following commands. The first checks the adapters and specializes the conditional classification to rows 199 and 200. Omit `--level-table` to check the generic proof without supplying the published data. The second links the analytic pair proof independently. The third checks the Jacobi and norm arguments against the pinned Mathlib, building its Jacobi symbol module if missing. The last runs the full upstream verifier, checks the audits and compiles the factorial link. With the level table it also type-checks `publishedTwo`, the two-factor equivalence with the sole mathematical assumption `SpectralRows row199 row200`.

```sh
python -B upstream/verify_bridge.py --adapters-only --level-table path/to/level.inc
python -B upstream/verify_bridge.py --pair-only
python -B upstream/verify_bridge.py --jacobi-only
python -B upstream/verify_bridge.py --level-table path/to/level.inc
```

The older two-factor route via [Solution.lean](Solution.lean) still takes `OddCutoff` and `ModularExclusion`. The C# search is independent of the Lean proofs.

Compile the manuscripts with `tectonic paper/product.tex`, `tectonic paper/odd.tex` and `tectonic paper/lucas.tex`.
