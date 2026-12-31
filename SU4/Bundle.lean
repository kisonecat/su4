/-
The bundle argument follows Tau Ceti's Singular/SpecialUnitary.lean.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in Tau Ceti's LICENSE.
-/
module

public import SU4.Degree
public import TauCeti.AlgebraicTopology.Singular.SpecialUnitary
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# The groups of SU(4)

Filter SU(4) by a fibre of its first-column projection. The fibre has homology
in degrees 0, 3, 5, 8 and the relative groups occur in degrees 7, 10, 12, 15.
The degree-eight class comes from the fibre even though it lies above the
dimension of the base. We use the exact sequence of the pair in both ranges.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicTopology Metric Module TauCeti

namespace SU4.Bundle

abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ
abbrev Base := sphere (0 : EuclideanSpace ℝ (Fin (7 + 1))) 1

theorem card : Fintype.card (Fin (7 + 1)) = 7 + 1 := Fintype.card_fin _

def realSphere : sphere (0 : EuclideanSpace ℂ (Fin 4)) 1 ≃ₜ Base :=
  sphereHomeomorphOfFinrankEq (by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin])

def proj : TopCat.of G ⟶ TopCat.of Base :=
  TopCat.ofHom ⟨specialUnitarySphereMap 3, continuous_specialUnitarySphereMap ℂ 3⟩ ≫
    (TopCat.isoOfHomeo realSphere).hom

theorem serre : TauCeti.TopCat.serreFibrations proj :=
  MorphismProperty.RespectsIso.postcomp TauCeti.TopCat.serreFibrations _ _
    (specialUnitarySphereMap_mem_serreFibrations (𝕜 := ℂ) (n := 3))

abbrev fiber (b : Base) : Set G := proj ⁻¹' {b}

def trivialFiber (b : Base) : SU3 ≃ₜ fiber b :=
  let h := exists_trivialization_specialUnitarySphereMap (𝕜 := ℂ) (n := 3)
    (realSphere.symm b)
  (h.choose.preimageSingletonHomeomorph h.choose_spec).symm.trans (Homeomorph.setCongr (by
    ext A
    exact realSphere.eq_symm_apply))

abbrev pair := TopPair.ofSubset (proj ⁻¹' {spherePolePoint card})

variable (R : Type) [CommRing R]

abbrev homology (X : Type) [TopologicalSpace X] (k : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj (TopCat.of X)

def fiberIso (b : Base) (k : ℕ) : homology R (fiber b) k ≅ homology R SU3 k :=
  ((trivialFiber b).toHomotopyEquiv.singularHomologyIso _ k).symm

theorem fiberZero (b : Base) {k : ℕ} (h : ¬ (k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8)) :
    IsZero (homology R (fiber b) k) :=
  (isZero_singularHomology_specialUnitaryGroup_three R (by omega) (by omega)
    (by omega) (by omega)).of_iso (fiberIso R b k)

theorem relativeZero {k : ℕ} (h : ¬ (k = 7 ∨ k = 10 ∨ k = 12 ∨ k = 15)) :
    IsZero (pair.singularHomology (ModuleCat.of R R) k) := by
  by_cases hk : k < 7
  · exact TauCeti.TopCat.isZero_singularHomology_sphereFibration_of_lt card serre R hk
  obtain ⟨q,rfl⟩ : ∃ q, k = q + 7 := ⟨k - 7, by omega⟩
  exact (fiberZero R (sphereTopCellCenter card) (k := q) (by omega)).of_iso
    (TauCeti.TopCat.sphereFibrationSingularHomologyIso card serre R (by decide) q)

def fromFiber {k : ℕ} (hk : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8) :
    homology R G k ≅ homology R SU3 k :=
  (@asIso _ _ _ _ _ (pair.isIso_homologyMap_map_of_isZero (ModuleCat.of R R)
    (n := k) (relativeZero R (by omega)) (relativeZero R (by omega)))).symm ≪≫
    fiberIso R _ k

def shifted (q : ℕ) (hq : q = 0 ∨ q = 3 ∨ q = 5 ∨ q = 8) :
    homology R G (q + 7) ≅ homology R SU3 q :=
  TauCeti.TopCat.singularHomologySphereFibrationIsoOfIsZero card serre R
    (by decide) (m := q + 6) (q := q) rfl
    (fiberZero R _ (by omega)) (fiberZero R _ (by omega)) ≪≫ fiberIso R _ q

def supported (k : ℕ) : Prop :=
  k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 15

theorem vanishes {k : ℕ} (hk : ¬ supported k) : IsZero (homology R G k) := by
  unfold supported at hk
  exact pair.isZero_singularHomology_fst_of_isZero (ModuleCat.of R R)
    (fiberZero R _ (k := k) (by omega)) (relativeZero R (by omega))

def homologyIso {k : ℕ} (hk : supported k) : homology R G k ≅ ModuleCat.of R R :=
  if hf : k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 8 then
    fromFiber R hf ≪≫ singularHomologySpecialUnitaryGroupThreeIso R hf
  else
    eqToIso (congrArg (homology R G) (by unfold supported at hk; omega : k = k - 7 + 7)) ≪≫
      shifted R (k - 7) (by unfold supported at hk; omega) ≪≫
      singularHomologySpecialUnitaryGroupThreeIso R (by unfold supported at hk; omega)

theorem projective (k : ℕ) : CategoryTheory.Projective (homology R G k) := by
  by_cases h : supported k
  · exact CategoryTheory.Projective.of_iso (homologyIso R h).symm inferInstance
  · exact CategoryTheory.Projective.of_iso (vanishes R h).isoZero.symm inferInstance

def cohomologyEquiv {k : ℕ} (hk : supported k) :
    (TopCat.of G).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k ≃ₗ[R] R :=
  (TopCat.of G).singularCohomologyLinearEquivOfHomologyLinearEquiv (ModuleCat.of R R)
    (fun j _ => projective R j) (homologyIso R hk).toLinearEquiv

end SU4.Bundle
