# Reading the formal proof

The [least-element theorem](Boyd/FirstLimit.lean#L25) combines two independent statements. The first puts $\rho$ in the derived set. The second bounds every point of that set from below. The [explicit theorem](Boyd/Explicit.lean#L67) expands the conventions needed to interpret both statements.

The directory names follow the mathematics. The namespaces `Manuscript.D23` and `Manuscript.D26` retain the original draft numbers so that existing theorem references remain usable.

| Draft | Main files |
| --- | --- |
| 23 — Sparse quotients | [Entropy](Boyd/Entropy/), [Sparse](Boyd/Sparse/) |
| 26 — Specialization | [Specialization](Boyd/Specialization/), [Heights](Boyd/Heights/), [Relations](Boyd/Relations/), [Differential](Boyd/Differential/), [Curves](Boyd/Curves/) |
| 27 — The first limit point | [Lower bound](Boyd/LowerBound/), [Attainment](Boyd/Attainment/), [Limit reduction](Boyd/LimitReduction.lean) |

## Matching the statement

For $P\in\mathbb Z[z]$ write $F$ for the image of $P$ in $\mathbb C[z]$. In [the root formula](Boyd/Statement.lean), Lean uses

$$
M(P)=|\operatorname{lc}(F)|\prod_{\alpha\in\operatorname{roots}(F)}\max(1,|\alpha|).
$$

The roots form a multiset. In particular, the leading coefficient and root multiplicities are part of the measure. The coefficient of $z^i$ in $P^{\mathrm{rev}}$ is the coefficient of $z^{d-i}$ in $P$ for $0\le i\le d$. The explicit statement requires a mismatch for each sign, allowing the two witnessing indices to differ.

The definition of an accumulation point requires $0<|M(P)-x|<\varepsilon$ for every $\varepsilon>0$ with a possibly different eligible polynomial for each $\varepsilon$. This excludes the spurious case of infinitely many polynomials having one fixed value.

The candidate is specified by the exact integral

$$
\rho=\exp\left(\frac{1}{2\pi}\int_0^{2\pi}
\frac{1}{2\pi}\int_0^{2\pi}\log|1+e^{it}+e^{is}|\,ds\,dt\right).
$$

[The inner integral is integrable for every fixed outer angle](Boyd/Explicit.lean). Jensen's formula identifies the inner average with $\log^+ |1+e^{it}|$, which is continuous in $t$. The decimal approximation in the README plays no role in the statement.

## Attainment

The sequence is $T_n(z)=1+z+z^n$ along $n=6k$. The [trinomial proof](Boyd/Attainment/Trinomials.lean) establishes three facts.

1. [Eligibility](Boyd/Attainment/Trinomials.lean#L135) follows by excluding common roots with the reversal, then bounding the measures of possible factors. A [Smyth-type estimate](Boyd/LowerBound/Smyth.lean) gives $M(R)^2\ge449/258$ for the relevant nonreciprocal factors. Two such factors would contradict $M(T_n)^2\le3$.
2. [Convergence](Boyd/Attainment/Trinomials.lean#L257) follows from [Boyd–Lawton specialization](Boyd/Specialization/BoydLawton.lean).
3. [Strict inequality](Boyd/Attainment/Trinomials.lean#L1669) gives $M(T_{6k})>\rho$ for $k\ge9$. This supplies the punctured-neighborhood condition needed for [attainment](Boyd/Attainment/Trinomials.lean#L1798).

## From an accumulation point to a Laurent polynomial

Start with eligible polynomials whose distinct measures converge to $x$. A tail has bounded logarithmic Mahler measure. The [entropy argument](Boyd/Entropy/) and [sparse quotient theorem](Boyd/Sparse/QuotientTheorem.lean) give a [uniform bound](Boyd/Specialization/UnivariateQuotients.lean#L81) for the total coefficient length of a pair $A,B$ satisfying $PB=P^{\mathrm{rev}}A$.

Pass to a subsequence with [fixed coefficient lists](Boyd/Specialization/CoefficientLists.lean) and form the [relation lattice](Boyd/Specialization/RelationLattice.lean). In the resulting free lattice, each nonzero character eventually avoids the kernels of the specialization maps. After cancellation one obtains [fixed coprime forms](Boyd/Specialization/LimitPairs.lean) $U,V$. Their specializations are $P$ and its reversal multiplied by the same Laurent factor.

The finite-relation result below forces every nonzero root of that common factor to be torsion, eventually. Primitivity and [the torsion-root calculation](Boyd/Specialization/TorsionRoots.lean) make its measure one. Consequently $x=M(U)$. If the affine dimension of the support of $U$ were at most one, the specialized measures would be [eventually constant](Boyd/Specialization/LowRank.lean#L65). Thus $U$ has Newton dimension at least two and is coprime to its reciprocal.

## Uniform relations at common zeros

The manuscript uses a result of [Bombieri, Masser and Zannier](https://doi.org/10.1093/imrn/rnm057), in the formulation of [Amoroso, Sombra and Zannier, Theorem 2.2](https://arxiv.org/pdf/1412.8059#page=4). The formal argument proves the following [qualitative instance](Boyd/LimitReduction.lean#L40) for substitutions without torsion multipliers. It makes no effectivity claim.

For each coprime nonzero pair $P,Q$ in $\mathbb Z[\mathbb Z^q]$, there is a **finite** set $B\subset\mathbb Z^q\setminus\{0\}$ such that

$$
P(\xi^{a_1},\dots,\xi^{a_q})=Q(\xi^{a_1},\dots,\xi^{a_q})=0,\quad
\xi\in\mathbb C^\times\setminus\mu_\infty
\quad\Longrightarrow\quad
\exists v\in B,\quad v\cdot a=0.
$$

The order of quantifiers matters. The same set $B$ works for all $a$ and $\xi$. The [induction](Boyd/Relations/Induction.lean) starts in [ranks zero and one](Boyd/Relations/RankZeroAndOne.lean) and [rank two](Boyd/Relations/RankTwo.lean). After [primitive reduction](Boyd/Relations/PrimitiveReduction.lean), the proof separates three cases.

### Translates

If the common zero lies on a one-parameter translate contained in both zero sets, group the terms into vanishing sums with equal weights along its direction. The supports allow only finitely many such partitions. The [slice argument](Boyd/Relations/SliceEquations.lean) extracts two coprime equations in a smaller lattice. [Descent](Boyd/Relations/TranslateDescent.lean#L250) collects the exceptional relations from the lower rank over every relevant partition.

### Isolated points of a plane section

Away from translates, the [height bound](Boyd/Heights/TorusPoints.lean#L268) gives $A h(\xi)\le H$ for $A=\max_i|a_i|$. A two-dimensional section has a basis $u,w$ with $a=\alpha u+\beta w$ and controlled product of norms. For an isolated intersection, the [resultant and conjugate count](Boyd/Relations/IsolatedPoints.lean) bound the degree of $\xi$ by a constant times $A^{(q-2)/(q-1)}$. The [Dobrowolski bound](Boyd/Heights/Dobrowolski.lean) with $\varepsilon=1/q$ then bounds $A$, since

$$
\frac{q-2}{q-1}\left(1+\frac{1}{q}\right)<1.
$$

Hence sufficiently large exponents outside the translate case must yield a [common component through the point](Boyd/Relations/PlaneSections.lean).

### Common curves

The [component argument](Boyd/Curves/CommonComponents.lean#L52) treats vertical components directly as translates. On a nonvertical irreducible component, choose a [generic point](Boyd/Curves/GenericPoint.lean#L80) $(x,y)$ in a subfield of $\mathbb C$ with derivation $Dx=x$. Put $c=Dy/y$. The Laurent monomial with exponent $v$ on the section has logarithmic derivative $v\cdot u+(v\cdot w)c$.

* If $Dc=0$, [separation by eigenvalues](Boyd/Curves/ConstantSlope.lean) splits each vanishing sum into blocks of equal logarithmic derivative. The kernel of evaluation at the generic point is precisely the principal ideal of the component. The block identities therefore hold at the prescribed point and give a common translate.
* If $Dc\ne0$, [Taylor expansion](Boyd/Differential/Taylor.lean) produces a [formal arc](Boyd/Curves/FormalArcs.lean) whose slope series has nonzero linear term. For any sequence of such sections, take a coefficientwise ultralimit. The series $1$ and the limiting slope $c(t)$ remain linearly independent over the coefficient field.

In the second case the torus coordinates $X_i$ satisfy $X_i'=X_iY_i'$ with $Y_i=u_i t+w_i C(t)$, where $C'(t)=c(t)$ and $u_i,w_i$ now denote the limiting weights. [Elimination](Boyd/Curves/Elimination.lean#L119) makes every projection onto $q-1$ coordinates algebraically dependent. Adjoining the two series $t,C(t)$ therefore leaves the [transcendence degree](Boyd/Curves/TranscendenceDegree.lean#L69) of the field generated by the $X_i,Y_i$ at most $q$.

[Ax's differential theorem in formal series](Boyd/Differential/Ax.lean#L41), proved using [Rosenlicht's argument](Boyd/Differential/Rosenlicht.lean#L253), supplies a nonzero **ordinary integer** vector $v$ with $\sum_i v_iY_i'=0$. Independence of $1,c(t)$ gives $v\cdot u=v\cdot w=0$ in the ultraproduct. Both equalities hold on an ultrafilter-large set of indices. If no finite list worked, one could choose the $n$th section to avoid every nonzero vector of norm at most $n$, contradicting this fixed relation. This [uniformity argument](Boyd/Relations/Uniformity.lean#L51) completes the [finite-relation theorem](Boyd/Curves/CommonComponents.lean#L98).

For the differential-algebraic background, see James Ax, [*On Schanuel’s conjectures*](https://annals.math.princeton.edu/1971/93-2/p03), and Maxwell Rosenlicht, [*On Liouville’s theory of elementary functions*](https://msp.org/pjm/1976/65-2/pjm-v65-n2-p19-p.pdf). The formal proofs include [extension of derivations](Boyd/Differential/FieldExtensions.lean), [trace and norm identities](Boyd/Differential/TraceAndNorm.lean), and the [rational function calculation](Boyd/Differential/RationalFunctions.lean).

## The multivariate lower bound

The [comparison theorem](Boyd/LowerBound/Multivariate.lean#L756) proves $M(U)\ge\rho$. A [choice of direction](Boyd/LowerBound/MatchedDirections.lean#L1521) exposes a [binomial first difference](Boyd/LowerBound/FirstLayer.lean#L2892). After [clearing intermediate layers](Boyd/LowerBound/IntermediateLayers.lean#L1230), a [two-coefficient estimate](Boyd/LowerBound/SecondCoefficient.lean) and [discrete coefficient tests](Boyd/LowerBound/DiscreteTests.lean#L2959) force the comparison with a quadratic model whose averaged log measure is exactly $\log\rho$.

The proofs use [rational inequalities](Boyd/LowerBound/RationalEstimates.lean), including $\log\rho<32309/100000$. The [final reduction](Boyd/LimitReduction.lean) and the [main theorem](Boyd/FirstLimit.lean) combine the comparison with the specialization argument and attainment.
