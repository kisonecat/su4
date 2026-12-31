module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

public section

open AlgebraicTopology CategoryTheory

/-!
# Degrees of continuous self-maps of SU(4)

This is Corollary B on page 388 of Jim Fowler and Chris Kennedy,
*Constructions of self-maps of SU(4) via Postnikov towers* (2020).
The domain is the group of complex special unitary matrices with its
usual topology. No group homomorphism or basepoint condition is required.
-/

-- Comparator reads this statement separately from the proof in Solution.
set_option warningAsError false in
/-- Fowler and Kennedy, Corollary B. A continuous self-map of SU(4) of degree
`d` exists exactly when `d` is odd or divisible by eight. Degree means the
induced map on integral singular homology in dimension 15 is `d` times the
identity. This group is infinite cyclic, so either generator gives the
same integer. -/
theorem SU4.selfMapDegrees (d : ℤ) :
    (∃ f : C(Matrix.specialUnitaryGroup (Fin 4) ℂ, Matrix.specialUnitaryGroup (Fin 4) ℂ),
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 15).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f) = d • 𝟙 _) ↔
    Odd d ∨ 8 ∣ d := by
  sorry
