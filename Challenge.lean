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
The maps are continuous. They need not respect multiplication or fix
the identity.
-/

/-- The group of complex special unitary 4 × 4 matrices with its usual topology. -/
abbrev SU4 : Type := Matrix.specialUnitaryGroup (Fin 4) ℂ

namespace SU4

/-- The degree of `f` is the unique integer by which it multiplies
H₁₅(SU(4), ℤ). This group is infinite cyclic, so the choice of generator
does not affect the degree. -/
@[expose] noncomputable def degree (f : C(SU4, SU4)) : ℤ :=
  let H₁₅ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 15).obj (ModuleCat.of ℤ ℤ)
  Classical.epsilon fun d : ℤ => H₁₅.map (TopCat.ofHom f) = d • 𝟙 _

-- Keep the warning for Comparator's intentional placeholder local to this theorem.
set_option warningAsError false in
/-- Fowler and Kennedy, Corollary B. The degrees of continuous self-maps
of SU(4) are precisely the odd integers and the multiples of eight. -/
theorem selfMapDegrees (d : ℤ) :
    (∃ f : C(SU4, SU4), degree f = d) ↔ Odd d ∨ 8 ∣ d := by
  sorry

end SU4
