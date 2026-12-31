# Degrees of self-maps of SU(4)

This Lean 4 project proves Corollary B of Jim Fowler and Chris Kennedy,
[*Constructions of self-maps of SU(4) via Postnikov towers*](https://doi.org/10.4310/HHA.2020.v22.n2.a23),
Homology, Homotopy and Applications 22 (2020), 387–399, p. 388.

**A continuous self-map of SU(4) of degree $d$ exists exactly when $d$ is odd
or divisible by eight.** This includes zero and negative degrees. In particular
the degree can be $-8$ or $-7$, but cannot be $4$. The obstruction comes from
the way three odd-dimensional cohomology classes interact under pullback.

## Statement for Palomar

[`Challenge.lean`](Challenge.lean) states the result using only Mathlib.
`SU4` is the group of complex special unitary $4\times4$ matrices with its
usual topology. The theorem quantifies over all continuous self-maps.

```lean
import Solution
open SU4

example (d : ℤ) : (∃ f : C(SU4, SU4), degree f = d) ↔ Odd d ∨ 8 ∣ d :=
  SU4.selfMapDegrees d
```

`degree f` uses `Classical.epsilon` to select the integer by which $f$ acts
on $H_{15}(SU(4);\mathbb Z)$. This group is infinite cyclic, so the integer
exists, is unique and is independent of the choice of generator.

In [Solution.lean](Solution.lean), `SU4.degree_eq_iff_homology` proves that
`degree f = d` holds exactly when the induced map is $d$ times the identity.
[`SU4.hasDegree_iff_homology`](SU4/HomologyDegree.lean) proves that the
homology equation agrees with the cohomological definition of degree in
[`SU4.main`](SU4/Main.lean). The Kronecker pairing identifies cohomology
with the integral dual here, and takes pullback to precomposition with
the induced homology map. Tau Ceti supplies results used in the proof.

[comparator.json](comparator.json) selects only `SU4.selfMapDegrees`.
The independent Challenge contains one deliberate `sorry` for Comparator.
The Solution and its dependencies contain no proof gaps or project axioms.
Import `Solution` to use the proved declaration. The two files declare
the same theorem name and must be checked separately.

[formalization.yaml](formalization.yaml) records the source, scope, use of
AI, and review status following the [Palomar submission guide](https://palomar-registry.org/how-to-submit).

[`SU4.realization`](SU4/Conjugation.lean) gives explicit witnesses.
[`SU4.necessity`](SU4/Main.lean) proves the restriction on degrees.
The proof of the second parity constraint uses based loops and ordinary
Steenrod squares. This gives a different argument from §4.2 of the paper.

**Theorem A remains conditional.** It classifies triples of multipliers
by the conditions $t_3\equiv t_5\pmod{2}$ and $t_3\equiv t_7\pmod{6}$.
The formal statement [`SU4.TheoremA`](SU4/Sphere.lean) is separate from
the proof of Corollary B.

## Build and inspect

The pins are Lean 4.37.0, [Tau Ceti v4.37.0](https://github.com/TauCetiProject/TauCeti/tree/v4.37.0)
and the same Mathlib commit as that release. The complete revisions are in
`lake-manifest.json`. Run these commands in the directory containing `lakefile.toml`.
For a fresh checkout the first line saves space by fetching a single Tau Ceti
snapshot. Skip that line if Lake already has the package.

```sh
git clone --depth 1 --branch v4.37.0 https://github.com/TauCetiProject/TauCeti .lake/packages/TauCeti
lake exe cache get
lake cache get --package=TauCeti --mappings-only
lake build
lake test
lake comparator
```

The mappings file is an index. The default target builds only this project
and the modules it imports. Avoid the whole-library target `lake build TauCeti`
and the full Tau Ceti cache download when disk space is limited.

The expected placeholder warning comes from `Challenge.lean` alone.
[Audit.lean](Audit.lean) checks examples and the axiom dependencies of the SU4
library and Solution. It rejects imports of Challenge and allows only
`propext`, `Classical.choice` and `Quot.sound`. Comparator checks the
statement and proof independently. Its sandbox requires Linux and Bubblewrap.
On NixOS, if the sandbox cannot find `dirname`, expose the Nix store paths
for coreutils and Git on the command's search path.

```sh
PATH="$(dirname "$(readlink -f "$(command -v dirname)")"):$(dirname "$(readlink -f "$(command -v git)")"):$PATH" lake comparator
```

The following commands inspect the closed theorem, the main steps, and the
separate conditional results.

```lean
module
import SU4
import Solution
meta import SU4.Arithmetic

#check SU4.degree
#check SU4.degree_eq_iff_homology
#check SU4.selfMapDegrees
#print axioms SU4.selfMapDegrees
#print SU4.CorollaryB
#print SU4.TheoremA
#check SU4.main
#print axioms SU4.main
#check SU4.integralGenerator
#check SU4.existsUnique_degree
#check SU4.axisTests
#check SU4.generators
#check SU4.degree_product
#check SU4.power_degree
#check SU4.conjugationSigns
#check SU4.witness_hasDegree
#check SU4.realization
#check SU4.Rotation.detects7
#check SU4.squareHit
#check SU4.HasMultidegree.parity35
#check SU4.Loops.card_six
#check SU4.Loops.half_exists
#check SU4.Loops.sq_half_ne
#check SU4.Loops.obstruction
#check SU4.HasMultidegree.parity37
#check SU4.necessity
#check SU4.theoremA
#check SU4.corollaryB_of_theoremA
#check SU4.Multi.exists_product_iff
#eval SU4.Multi.exponents 16  -- (3, -1)
```

## How the proof works

[`SU4.G`](SU4/Degree.lean) is mathlib's `Matrix.specialUnitaryGroup (Fin 4) ℂ`.
The maps are continuous maps `C(G,G)`. For a self-map $f$, `HasMultiplier f n k`
requires an integral class $x$ for which $j\mapsto jx$ is a bijection from
$\mathbb Z$ onto $H^n(G;\mathbb Z)$ and $f^*x=kx$. The definition of
`HasDegree` uses $n=15$. The other three multipliers use $n=3,5,7$.
Lean proves uniqueness, independence of the generator, the composition law
and homotopy invariance.

Since $x_3\smile x_5\smile x_7$ generates the top group, naturality of cup
product gives $\deg f=t_3t_5t_7$. The two mod-2 congruences force these
three factors to be all odd or all even. The latter case gives divisibility
by eight. [Arithmetic.lean](SU4/Arithmetic.lean) proves, without any topology
hypotheses, that the products of admissible triples are exactly these integers.

### Concrete witnesses for ordinary degree

The realization argument uses the pointwise group law from §5. The generators
are primitive, so pointwise multiplication adds multidegrees.
The identity and entrywise complex conjugation have triples
$(1,1,1)$ and $(1,-1,1)$. Thus the continuous map

$$F_{i,j}(A) = A^i\,\overline A^{\,j}$$

has triple $(i+j,i-j,i+j)$ by
[`diagonal_multidegree`](SU4/Classification.lean). The definition `witness d`
chooses the following exponents, including for negative $d$.

| Degree | $i$ | $j$ | Triple |
|---|---|---|---|
| $2n+1$ | $n+1$ | $-n$ | $(1,2n+1,1)$ |
| $8n$ | $1+n$ | $1-n$ | $(2,2n,2)$ |

For example, $A\mapsto A^3\overline A^{-1}$ has triple $(2,4,2)$ and
degree 16. The ordinary-degree proof needs neither
the mod-3 congruence nor the lift through the last-column projection.

### The additive calculation

[Bundle.lean](SU4/Bundle.lean) applies Tau Ceti's SU(3) calculation and sphere
fibration theorems to the first-column bundle over the seven-sphere. The fibre
has homology in degrees 0, 3, 5, 8 and the relative groups are shifted up by 7.
The exact sequence gives one free rank-one module in each of the eight degrees
and zero elsewhere. Universal coefficients give the same additive result for
cohomology.

[Compare.lean](SU4/Compare.lean) identifies the project's cohomology with
Tau Ceti's by evaluating cochains on singular simplices. It proves compatibility
with pullback and integral cup product. [Groups.lean](SU4/Groups.lean) applies
the comparison to show that degree and multidegree exist uniquely for every
map. In particular, zero and one belong to the degree set unconditionally.

[Axes.lean](SU4/Axes.lean) uses Künneth to prove `SU4.axisTests`. Every nonzero
summand in total degree 3, 5 or 7 has one factor of degree zero, so the two
restrictions determine the class. This supplies the primitivity argument.

### The top cup product

[Products.lean](SU4/Products.lean) proves the integral assertion by looking
at the pullback under multiplication, subtracting the two pure terms.
In degree 8 the component in bidegree $(3,5)$ takes $x_3\smile x_5$ to 1.
This proves the product generates the cyclic group, since an integer linear
functional taking the value 1 detects a generator. Repeating this with the
$(8,7)$ component proves the triple product generates degree 15.
[Consequences.lean](SU4/Consequences.lean) proves the power map $A\mapsto A^k$
has degree $k^3$ for every integer $k$, including negative powers.

### Conjugation

[Conjugation.lean](SU4/Conjugation.lean) compares the first-column bundle
over $S^{2k-1}$ with the identity fibration of the sphere. The relative
homology map in degree $2k-1$ is an isomorphism because it is computed by
the map on degree-zero homology of the fibres. The fibre has zero homology
in degree $2k-1$ for $k=2,3,4$, so the absolute projection is injective in
that degree. Conjugation on the base has real determinant $(-1)^k$.
Block inclusions preserve the lower homology groups, giving the three signs
on SU(4). Naturality of the Kronecker pairing gives the same signs in cohomology.

### Detecting the three generators

[Rotation.lean](SU4/Rotation.lean) constructs
$j_n:S^1\times\mathbb{CP}^n\to\mathrm{SU}(n+1)$ for Tau Ceti's model of
projective space. Rotate the chosen line by $z$ and compensate by rotating
the last coordinate line by $z^{-1}$. For $n>0$, the first column is
$e_0+(z-1)\overline{v_0}v$ for a unit vector $v$ on the chosen line.

[Detection.lean](SU4/Detection.lean) shows that whenever this column differs
from $e_0$, the difference determines the line and then the phase.
The column map is injective on this open set, hence a local homeomorphism
there by invariance of domain. A point with a single preimage gives
nonzero degree modulo two. Padding a line with an initial zero restricts
$j_{n+1}$ to the block inclusion of $j_n$. This proves that $j_3^*$ is
injective with mod-two coefficients in all three degrees 3, 5, 7.

### The first parity constraint

[Primary.lean](SU4/Primary.lean) uses the slant product along the circle
and the cohomology ring of $\mathbb{CP}^3$. Write $a,b$ for the generators
of degree one and two pulled back from the two factors. The integral
generators in degrees three and five on the product are $a\smile b$
and $a\smile b^2$. Modulo two, these are the pullbacks of the corresponding
generators on SU(4). The cochain computation in [Cartan.lean](SU4/Cartan.lean)
gives

$$Sq^2\rho_2(a\smile b)=\rho_2(a\smile b^2).$$

Naturality and injectivity in degree five give $Sq^2\rho_2 x_3=\rho_2 x_5$.
Applying naturality again to any continuous self-map proves
$t_3\equiv t_5\pmod{2}$.

### The second parity constraint

Let $\Omega G$ be the space of paths in $G$ from the identity to itself.
The proof uses a bound on the size of $H^6(\Omega G;\mathbb F_2)$ and
four explicit tests. Here are the steps in [Main.lean](SU4/Main.lean)
and the files it imports.

**1. Bound the size of the group.** For a fibration $F\to E\to S^{d+1}$,
the long exact sequence of $(E,F)$ and the relative homology of the
fibration over the sphere give the inequality

$$\dim H_{q+d}(F)\leq \dim H_q(F)+\dim H_{q+d}(E)$$

over $\mathbb F_2$. In degrees below $d$ the total space alone gives
an upper bound. [LoopBound.lean](SU4/LoopBound.lean) starts with the
contractible based path space over $G$ and composes the endpoint map
with the projection to $S^7$. Restrict the endpoint fibration over
$\mathrm{SU}(3)$ and repeat, then do the same over $\mathrm{SU}(2)$.

| Base sphere | Bound on $H_2$ of the fibre | $H_4$ | $H_6$ |
|---|---:|---:|---:|
| $S^7$ | 0 | 0 | 1 |
| $S^5$ | 0 | 1 | 1 |
| $S^3$ | 1 | 2 | 3 |

The final fibre is the based loop space. Duality over the field gives
at most eight elements in its degree-six cohomology.

**2. Construct an integral class.** [Suspension.lean](SU4/Suspension.lean)
slants evaluation $S^1\times\Omega G\to G$ by the fundamental class of
the circle. Denote the suspensions of $x_3,x_5,x_7$ by $u,v,w$.
Since the evaluation at the basepoint is constant, the primary square
formula applied to the evaluation pullback gives an integral class
$y\in H^4(\Omega G;\mathbb Z)$ with

$$2y=u^2-v.$$

**3. Distinguish three classes.** Write $P=\mathbb{CP}^3$ and let
$\beta:P\to\Omega G$ be adjoint to $j_3$. Bars denote reduction modulo two.
Consider the three classes

$$D=Sq^2(\bar y),\qquad X=\overline{u^3},\qquad T=\overline{u\,y}.$$

- [LoopTests.lean](SU4/LoopTests.lean) proves $D\ne 0$ using the product of
  two copies of $\beta$ on $P\times P$. The pullback of $y$ is the sum
  of the two individual pullbacks plus the mixed term $B_1 B_2$, where
  $B=\beta^*u$. This follows by expanding $2y$ and cancelling two in the
  torsion-free cohomology of the product. The two individual squares
  vanish since $Sq^2$ kills reductions of integral degree-four classes
  on $P$. The mixed term gives $\bar B_1^2\bar B_2+\bar B_1\bar B_2^2$,
  which is nonzero by slanting along the first factor.
- Pullback along $\beta$ kills $D$ and detects $X$ since $\bar B^3\ne0$.
- Add the pullbacks along $\beta$ and its pointwise inverse. The sum
  kills both $D$ and $X$. It detects $T$ since inversion changes $u$ to
  $-u$ and takes $y$ on this family to $B^2-\beta^*y$.

**4. Rule out a fourth independent class.** Suppose $g:P\to\Omega G$
satisfies $g^*u=0$. Its pullback kills $D,X,T$. If it detected $\bar w$,
the four classes would have 16 distinct binary sums, contradicting the
bound of eight. Hence $g^*\bar w=0$.

For a self-map $f$, put $h(A)=f(A)A^{-t_3}$. Its multipliers in degrees
three and seven are $0$ and $t_7-t_3$. Apply the last step to the family
obtained from $\beta$ by applying $h$ to each loop and multiplying on the
right by $h(1)^{-1}$. This adjustment keeps loops based and preserves the
multipliers. Since $\beta^*\bar w\ne0$, the difference $t_7-t_3$ is even.
This proves the second congruence, completing the necessity argument.

### Additional inputs for Theorem A

The conditional theorem [`theoremA`](SU4/Sphere.lean) is stated using
`ParityOperations` from the paper's approach. The two mod-two congruences
are now available directly. The stronger classification also needs the
mod-3 operation from §2 and `SphereData`. Put $p:G\to S^7$ equal to the last column. The needed
facts are vanishing of $H^3$ and $H^5$ on the sphere, a class pulling back
to $x_7$, and $g:S^7\to G$ with $\deg(p\circ g)=6$.

[Column.lean](SU4/Column.lean) reduces the last requirement to existence of
sphere maps of prescribed degree, the relevant part of the homotopy exact
sequence and the order-six calculation for $\pi_6(SU(3))$. Lean proves that
$g\circ p$ then contributes $(0,0,6)$. Together the three maps generate
every allowed triple, with coefficients $(t_3+t_5)/2$, $(t_3-t_5)/2$ and
$(t_7-t_3)/6$. This gives an alternative to formalizing the Postnikov
tower of §§3–4. The deduction of Corollary B from Theorem A and the
generator calculation is also checked separately.

## Cohomology library

- [Cochains](SU4/Cochains.lean) defines simplicial cochains over a commutative
  ring, proves $d^2=0$ and defines pullback on the quotient of cocycles by
  coboundaries. It uses `TopCat.toSSet` for singular cohomology.
- [Cup](SU4/Cup.lean) proves the Alexander–Whitney coboundary formula,
  independence of representatives, naturality and the integer scaling law.
- [Homotopy](SU4/Homotopy.lean) identifies integral cochains with morphisms
  from mathlib's chain groups and uses the chain homotopy from a continuous homotopy.
- [Reduction](SU4/Reduction.lean) proves the kernel of reduction modulo a
  positive integer $m$ is $mH^n$.
- [Square](SU4/Square.lean) constructs $Sq^2:H^3(-;\mathbb F_2)\to H^5(-;\mathbb F_2)$
  using cup-one, with cup-two for additivity. [Cartan](SU4/Cartan.lean)
  supplies the specific product calculation used above.
- [Square4](SU4/Square4.lean) constructs $Sq^2$ in degree four using
  cup-two and cup-three. [Cartan4](SU4/Cartan4.lean) proves the product
  formula for reductions of integral degree-two classes.

## Credits and license

Jim Fowler is the author and maintainer of this formalization of a result
by Jim Fowler and Chris Kennedy. Fowler directed the project. OpenAI Codex
developed the loop-space argument and wrote the Lean proofs, tests and
documentation. [formalization.yaml](formalization.yaml) describes the use
of AI and the verification performed.

The formalization is licensed under the [Apache License 2.0](LICENSE).
[Bundle.lean](SU4/Bundle.lean) adapts an argument by the
[Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti)
under the same license.
