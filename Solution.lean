module

public import SU4.HomologyDegree

public section

open AlgebraicTopology CategoryTheory

-- Use the same instance path to the usual topology on ℂ as in Challenge.
attribute [local instance 1100] NormedField.toNormedCommRing

/-- The group of complex special unitary 4 × 4 matrices with its usual topology. -/
abbrev SU4 : Type := Matrix.specialUnitaryGroup (Fin 4) ℂ

namespace SU4

/-- The degree of `f` is the unique integer by which it multiplies
H₁₅(SU(4), ℤ). This group is infinite cyclic, so the choice of generator
does not affect the degree. -/
@[expose] noncomputable def degree (f : C(SU4, SU4)) : ℤ :=
  let H₁₅ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 15).obj (ModuleCat.of ℤ ℤ)
  Classical.epsilon fun d : ℤ => H₁₅.map (TopCat.ofHom f) = d • 𝟙 _

/-- The integer selected by `degree` agrees with the cohomological degree. -/
theorem degree_eq_iff_hasDegree (f : C(SU4, SU4)) (d : ℤ) :
    degree f = d ↔ HasDegree f d := by
  have hex : ∃ k : ℤ, (Sign.Hₙ 15).map (TopCat.ofHom f) = k • 𝟙 _ := by
    obtain ⟨k, hk⟩ := (existsUnique_degree f).exists
    exact ⟨k, (hasDegree_iff_homology f k).mp hk⟩
  have hd : HasDegree f (degree f) :=
    (hasDegree_iff_homology f _).mpr (Classical.epsilon_spec hex)
  exact ⟨fun h => h ▸ hd, fun h => hd.unique h⟩

/-- The action on top integral homology determines the degree and conversely. -/
theorem degree_eq_iff_homology (f : C(SU4, SU4)) (d : ℤ) :
    degree f = d ↔ (Sign.Hₙ 15).map (TopCat.ofHom f) = d • 𝟙 _ :=
  (degree_eq_iff_hasDegree f d).trans (hasDegree_iff_homology f d)

/-- Fowler and Kennedy, Corollary B. The degrees of continuous self-maps
of SU(4) are precisely the odd integers and the multiples of eight. -/
theorem selfMapDegrees (d : ℤ) :
    (∃ f : C(SU4, SU4), degree f = d) ↔ Odd d ∨ 8 ∣ d := by
  rw [← SU4.main d]
  exact exists_congr fun f => degree_eq_iff_hasDegree f d

end SU4
