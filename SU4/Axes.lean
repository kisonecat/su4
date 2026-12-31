module
public import SU4.Groups
public import SU4.Primitive
public import TauCeti.AlgebraicTopology.Cohomology.Kunneth
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

/-!
# Detection on the axes

On G × G the sum of the maps in cohomology induced by (x,y) ↦ (x,1) and
(x,y) ↦ (1,y) is the identity in degrees 3, 5 and 7. Under Künneth every
nonzero summand has exactly one factor in degree zero.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped TensorProduct
attribute [local instance 1100] ModuleCat.instLinear
namespace SU4.Axes

abbrev U := 𝟙_ (ModuleCat.{0} ℤ)
abbrev X := TopCat.of G
abbrev C (n : ℕ) := X.singularCohomology U ℤ U n
abbrev cr (n : ℕ) := (X ⊗ X).singularCohomology (U ⊗ U) ℤ U n
abbrev constMap : X ⟶ X := TopCat.ofHom (ContinuousMap.const G (1 : G))

theorem finite (n : ℕ) : Module.Finite ℤ (Bundle.homology ℤ G n) := by
  by_cases h : Bundle.supported n
  · exact Module.Finite.equiv (Bundle.homologyIso ℤ h).symm.toLinearEquiv
  · have := ModuleCat.isZero_iff_subsingleton.mp (Bundle.vanishes ℤ h)
    infer_instance

/-- Evaluation at 1 splits off a copy of ℤ. The whole group is cyclic, so this suffices. -/
theorem const_zero (a : C 0) : TopCat.singularCohomologyMap constMap 0 a = a := by
  let e : C 0 ≃ₗ[ℤ] ℤ := Bundle.cohomologyEquiv ℤ (by unfold Bundle.supported; decide)
  let ev : C 0 →ₗ[ℤ] ℤ := TauCeti.singularCohomologyZeroEval (X := X) (1 : G)
  let u : C 0 := X.singularCohomologyZeroOne
  have hu : ev u = 1 := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne
    (X := X) (1 : G)
  have hs : Function.Surjective ev := fun k =>
    ⟨k • u, by rw [map_zsmul, hu, zsmul_eq_mul, mul_one, Int.cast_id]⟩
  have hi : Function.Injective ev := by
    have h := IsNoetherian.injective_of_surjective_endomorphism
      (ev.comp e.symm.toLinearMap) (hs.comp e.symm.surjective)
    intro x y he
    apply e.injective
    apply h
    simpa using he
  have ha : a = ev a • u := hi (by rw [map_zsmul,hu,zsmul_eq_mul,mul_one, Int.cast_id])
  rw [ha, map_zsmul]
  exact congrArg (fun b : C 0 => ev a • b)
    (TauCeti.singularCohomologyMap_singularCohomologyZeroOne constMap)

theorem const_odd {n : ℕ} (ho : Odd n) (a : C n) :
    TopCat.singularCohomologyMap constMap n a = 0 := by
  obtain ⟨x,rfl⟩ := (Compare.equiv ℤ G n).surjective a
  exact (Compare.natural ℤ (ContinuousMap.const G (1 : G)) x).symm.trans
    ((congrArg (Compare.equiv ℤ G n) (pull_const_odd ho (1 : G) x)).trans (map_zero _))

theorem unsupported {n : ℕ} (h : ¬ Bundle.supported n) (a : C n) : a = 0 := by
  obtain ⟨x,rfl⟩ := (Compare.equiv ℤ G n).surjective a
  rw [cohomology_zero h x, map_zero]

def insertL : X ⊗ X ⟶ X ⊗ X := (𝟙 X) ⊗ₘ constMap
def insertR : X ⊗ X ⟶ X ⊗ X := constMap ⊗ₘ (𝟙 X)

variable {n : ℕ}
theorem splitTensor (hn : n = 3 ∨ n = 5 ∨ n = 7) :
    (TopCat.singularCohomologyMap insertL n : cr n ⟶ cr n) +
      TopCat.singularCohomologyMap insertR n = 𝟙 (cr n) := by
  have : ∀ p, Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj U).obj X) :=
    Bundle.projective ℤ
  let κ := X.singularCohomologyKunneth X U U ℤ (λ_ U).hom n
  have : IsIso κ := X.isIso_singularCohomologyKunneth X n (fun p _ => finite p)
  rw [← cancel_epi κ]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h =>
    ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
  have ho : Odd n := by rcases hn with rfl|rfl|rfl <;> decide
  by_cases hp : Bundle.supported p
  · by_cases hq : Bundle.supported q
    · have hm : p = 0 ∨ q = 0 := by unfold Bundle.supported at hp hq; omega
      rcases hm with rfl|rfl
      · have e : q = n := by omega
        subst q
        simp [κ]
        unfold insertL insertR
        rw [← TauCeti.singularCross_naturality, ← TauCeti.singularCross_naturality]
        simp [const_zero, const_odd ho]
      · have e : p = n := by omega
        subst p
        simp [κ]
        unfold insertL insertR
        rw [← TauCeti.singularCross_naturality, ← TauCeti.singularCross_naturality]
        simp [const_zero, const_odd ho]
    · rw [unsupported hq b]
      simp
  · rw [unsupported hp a]
    simp

theorem split (hn : n = 3 ∨ n = 5 ∨ n = 7) :
    (TopCat.singularCohomologyMap insertL n : (X ⊗ X).singularCohomology U ℤ U n ⟶ _) +
      TopCat.singularCohomologyMap insertR n = 𝟙 _ := by
  let e := (X ⊗ X).singularCohomologyChainCoefficientIso ℤ U (λ_ U).symm n
  rw [← cancel_epi e.hom, Preadditive.comp_add, Category.comp_id,
    TopCat.singularCohomologyChainCoefficientIso_hom,
    ← TopCat.singularCohomologyChainCoefficientMap_naturality,
    ← TopCat.singularCohomologyChainCoefficientMap_naturality,
    ← Preadditive.add_comp, splitTensor hn, Category.id_comp]

theorem reconstruction (hn : n = 3 ∨ n = 5 ∨ n = 7) (z : H (G × G) n) :
    pull ContinuousMap.fst n (pull axisL n z) +
      pull ContinuousMap.snd n (pull axisR n z) = z := by
  rw [← pull_comp, ← pull_comp]
  apply (Compare.equiv ℤ (G × G) n).injective
  rw [map_add]
  unfold pull
  rw [Compare.natural, Compare.natural]
  exact ConcreteCategory.congr_hom (split hn) _

theorem detect (hn : n = 3 ∨ n = 5 ∨ n = 7) : DetectedOnAxes n := by
  intro x y h
  have h₁ : pull axisL n x = pull axisL n y := congrArg Prod.fst h
  have h₂ : pull axisR n x = pull axisR n y := congrArg Prod.snd h
  exact (reconstruction hn x).symm.trans (by rw [h₁, h₂, reconstruction hn])

end SU4.Axes

theorem SU4.axisTests : SU4.AxisTests :=
  ⟨Axes.detect (by decide), Axes.detect (by decide), Axes.detect (by decide)⟩
