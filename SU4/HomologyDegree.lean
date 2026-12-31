module

public import SU4.Main

/-!
# Degree on integral singular homology

Evaluate cohomology on homology by the Kronecker pairing. Since the
integral homology groups of SU(4) are free, this identifies cohomology
in each degree with the full integral dual. In degree 15, evaluation
against a class corresponding to an isomorphism to ℤ detects the
entire action on homology.
-/

public section
noncomputable section

open CategoryTheory AlgebraicTopology
open SU4.Sign (Hₙ U)
attribute [local instance 1100] ModuleCat.instLinear

namespace SU4

/-- The integral cohomology class of degree 15 acts on 15-cycles by evaluation. -/
def evaluateTop : H G 15 ≃+ ((Hₙ 15).obj (TopCat.of G) ⟶ U) :=
  (Compare.equiv ℤ G 15).trans
    (AddEquiv.ofBijective ((TopCat.of G).singularKronecker ℤ 15
      (R := U) (M := U)).toAddMonoidHom
      ((TopCat.of G).singularKronecker_bijective_of_projective_homology_lt
        (R := U) U 15 (fun i _ => Bundle.projective ℤ i)))

theorem evaluateTop_natural (f : Self) (x : H G 15) :
    evaluateTop (pull f 15 x) = (Hₙ 15).map (TopCat.ofHom f) ≫ evaluateTop x := by
  change (TopCat.of G).singularKronecker ℤ 15 (R := U) (M := U)
    (Compare.equiv ℤ G 15 (pull f 15 x)) = _
  unfold pull
  rw [Compare.natural,TopCat.singularKronecker_naturality]
  rfl

/-- The multiplier on cohomology equals the multiplier on top homology. -/
theorem hasDegree_iff_homology (f : Self) (d : ℤ) :
    HasDegree f d ↔ (Hₙ 15).map (TopCat.ofHom f) = d • 𝟙 _ := by
  have h : Bundle.supported 15 := by unfold Bundle.supported; decide
  constructor
  · intro hd
    let e := Bundle.homologyIso ℤ h
    obtain ⟨x,hx⟩ := evaluateTop.surjective e.hom
    rw [← cancel_mono e.hom,← hx,← evaluateTop_natural,hd.on_class,map_zsmul,
      Preadditive.zsmul_comp,Category.id_comp]
  · intro hd
    obtain ⟨x,hx⟩ := integralGenerator h
    refine ⟨x,hx,evaluateTop.injective ?_⟩
    rw [evaluateTop_natural,hd,Preadditive.zsmul_comp,Category.id_comp,map_zsmul]

end SU4
