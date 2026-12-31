module

public import SU4.HomologyDegree

public section

open AlgebraicTopology CategoryTheory

-- Use the same instance path to the usual topology on ℂ as in Challenge.
attribute [local instance 1100] NormedField.toNormedCommRing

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
  rw [← SU4.main d]
  exact exists_congr fun f => (SU4.hasDegree_iff_homology f d).symm
