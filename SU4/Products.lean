module

public import SU4.Axes
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Integral coefficients in the Künneth decomposition

Extract a bidegree after pulling back along multiplication. This permits
testing whether a cup product generates its group over ℤ, including its sign.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped TensorProduct
attribute [local instance 1100] ModuleCat.instLinear

namespace SU4.Products
open Axes Cohomology

abbrev source (n : ℕ) : ModuleCat.{0} ℤ := GradedObject.Monoidal.tensorObj Axes.C Axes.C n

def kun (n : ℕ) : source n ≅ (X ⊗ X).singularCohomology U ℤ U n :=
  have : ∀ p, Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj U).obj X) :=
    Bundle.projective ℤ
  X.singularCohomologyKunnethIso X n (fun p _ => Axes.finite p) ≪≫
    (X ⊗ X).singularCohomologyChainCoefficientIso ℤ U (λ_ U).symm n

variable {p q n : ℕ}

abbrev L (x : SU4.H G p) := SU4.pull (ContinuousMap.fst : C(G × G,G)) p x
abbrev R (x : SU4.H G p) := SU4.pull (ContinuousMap.snd : C(G × G,G)) p x

theorem kun_apply (a : SU4.H G p) (b : SU4.H G q) :
    (kun (p+q)).hom (GradedObject.Monoidal.ιTensorObj Axes.C Axes.C p q (p+q) rfl
        (Compare.equiv ℤ G p a ⊗ₜ[ℤ] Compare.equiv ℤ G q b)) =
      Compare.equiv ℤ (G × G) (p+q) (cup (L a) (R b)) := by
  rw [Compare.equiv_cup]
  unfold L R SU4.pull
  rw [Compare.natural, Compare.natural]
  simp only [kun, Iso.trans_hom, ModuleCat.comp_apply, TopCat.singularCohomologyKunnethIso_hom]
  erw [TopCat.singularCohomologyKunneth_ιTensorObj_tmul]
  rw [TauCeti.singularCross_eq_singularCup,
    TopCat.singularCohomologyChainCoefficientIso_hom]
  erw [← TopCat.singularCup_precomp, Category.comp_id]
  rfl

/-- An integral coordinate on the supported groups, extended by zero elsewhere. -/
def weight (n : ℕ) : Axes.C n →ₗ[ℤ] ℤ := by
  classical
  exact if h : Bundle.supported n then (Bundle.cohomologyEquiv ℤ h).toLinearMap else 0

def coeff (n : ℕ) : SU4.H G n →+ ℤ :=
  (weight n).toAddMonoidHom.comp (Compare.equiv ℤ G n).toAddMonoidHom

attribute [local instance 1100] TensorProduct.instModule

/-- Project to the summand with first degree r and multiply the two coordinates. -/
def projection (r n : ℕ) : source n ⟶ U :=
  GradedObject.Monoidal.tensorObjDesc fun i j _ => ModuleCat.ofHom
    (if i = r then TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ (weight i) (weight j)) else 0)

def test (r n : ℕ) : SU4.H (G × G) n →+ ℤ :=
  (((kun n).inv ≫ projection r n).hom.toAddMonoidHom).comp
    (Compare.equiv ℤ (G × G) n).toAddMonoidHom

theorem test_LR (r : ℕ) (a : SU4.H G p) (b : SU4.H G q) :
    test r (p+q) (cup (L a) (R b)) =
      if p = r then coeff p a * coeff q b else 0 := by
  change ((kun (p+q)).inv ≫ projection r (p+q)) (Compare.equiv ℤ _ _ _) = _
  rw [← kun_apply, ModuleCat.comp_apply, Iso.hom_inv_id_apply, projection,
    ← ConcreteCategory.comp_apply, GradedObject.Monoidal.ι_tensorObjDesc, ModuleCat.ofHom_apply]
  split <;> simp [*, coeff]


variable {Y : Type} [TopologicalSpace Y]

theorem cup_add (a : SU4.H Y p) (b c : SU4.H Y q) :
    cup a (b+c) = cup a b + cup a c := by
  apply (Compare.equiv ℤ Y _).injective
  rw [Compare.equiv_cup, map_add, map_add, map_add, Compare.equiv_cup, Compare.equiv_cup]

theorem add_cup (a b : SU4.H Y p) (c : SU4.H Y q) :
    cup (a+b) c = cup a c + cup b c := by
  apply (Compare.equiv ℤ Y _).injective
  rw [Compare.equiv_cup, map_add, map_add, LinearMap.add_apply, map_add,
    Compare.equiv_cup, Compare.equiv_cup]

private theorem equiv_cast (h : p+q = n) (a : SU4.H Y p) (b : SU4.H Y q) :
    Compare.equiv ℤ Y n (cast (congrArg (SU4.H Y) h) (cup a b)) =
      (TopCat.of Y).singularCup ℤ (λ_ U).inv (λ_ U).hom p q n h
        (Compare.equiv ℤ Y p a) (Compare.equiv ℤ Y q b) := by
  subst n
  exact Compare.equiv_cup a b

theorem commute (a : SU4.H Y p) (b : SU4.H Y q) :
    cup a b = ((-1 : ℤ)^(q*p)) • cast (congrArg (SU4.H Y) (Nat.add_comm q p)) (cup b a) := by
  apply (Compare.equiv ℤ Y _).injective
  rw [Compare.equiv_cup, map_zsmul, equiv_cast]
  have hμ : (β_ U U).hom ≫ (λ_ U).hom = (λ_ U).hom := by simp [U, unitors_inv_equal]
  exact TopCat.singularCup_gradedComm_tensorUnit _ ℤ hμ (Nat.add_comm q p) _ _

theorem assoc {r : ℕ} (a : SU4.H Y p) (b : SU4.H Y q) (c : SU4.H Y r) :
    cup (cup a b) c =
      cast (congrArg (SU4.H Y) (Nat.add_assoc p q r).symm) (cup a (cup b c)) := by
  apply (Compare.equiv ℤ Y _).injective
  rw [Compare.equiv_cup, Compare.equiv_cup, equiv_cast, Compare.equiv_cup]
  exact TopCat.singularCup_assoc_unit _ ℤ rfl rfl rfl (Nat.add_assoc p q r).symm _ _ _

theorem assoc' {r : ℕ} (a : SU4.H Y p) (b : SU4.H Y q) (c : SU4.H Y r) :
    cup a (cup b c) =
      cast (congrArg (SU4.H Y) (Nat.add_assoc p q r)) (cup (cup a b) c) := by
  rw [assoc, cast_cast, cast_eq]

theorem pullCup {Z : Type} [TopologicalSpace Z] (f : C(Y,Z)) (a : SU4.H Z p) (b : SU4.H Z q) :
    SU4.pull f _ (cup a b) = cup (SU4.pull f _ a) (SU4.pull f _ b) :=
  Cohomology.pull_cup (singMap f) a b

theorem LL (a : SU4.H G p) (b : SU4.H G q) : cup (L a) (L b) = L (cup a b) :=
  (pullCup _ a b).symm

theorem RR (a : SU4.H G p) (b : SU4.H G q) : cup (R a) (R b) = R (cup a b) :=
  (pullCup _ a b).symm

/-- The reduced coproduct under pointwise multiplication, removing the two pure terms. -/
def delta (n : ℕ) : SU4.H G n →+ SU4.H (G × G) n :=
  SU4.pull multiply n - SU4.pull ContinuousMap.fst n - SU4.pull ContinuousMap.snd n

theorem delta₈ (a : SU4.H G 3) (b : SU4.H G 5) :
    delta (3+5) (cup a b) = cup (L a) (R b) + (-1 : ℤ) • cup (p := 5) (q := 3) (L b) (R a) := by
  change SU4.pull multiply (3+5) (cup a b) - L (cup a b) - R (cup a b) = _
  have h₃ : SU4.pull multiply 3 a = L a + R a := axisTests.three.primitive (by decide) _
  have h₅ : SU4.pull multiply 5 b = L b + R b := axisTests.five.primitive (by decide) _
  rw [pullCup,h₃,h₅,add_cup,cup_add,cup_add,LL,RR,commute (R a) (L b)]
  rw [show ((-1 : ℤ)^(5*3)) = -1 by decide]
  change L (cup a b) + cup (L a) (R b) + ((-1 : ℤ) • cup (p := 5) (q := 3) (L b) (R a) + R (cup a b)) -
    L (cup a b) - R (cup a b) = _
  abel

theorem gen_of_unit (hn : Bundle.supported n) (u : SU4.H G n)
    (φ : SU4.H G n →+ ℤ) (hu : φ u = 1) : Generates u := by
  obtain ⟨v,hv⟩ := integralGenerator hn
  obtain ⟨k,hk⟩ := hv.2 u
  have hφ : k * φ v = 1 := by
    rw [← hu, ← hk, map_zsmul, zsmul_eq_mul, Int.cast_id]
  constructor
  · intro i j h
    have he := congrArg φ h
    simpa only [map_zsmul, hu, zsmul_eq_mul, mul_one, Int.cast_id] using he
  · intro x
    obtain ⟨m,rfl⟩ := hv.2 x
    refine ⟨m * φ v, ?_⟩
    change k • v = u at hk
    change (m * φ v) • u = m • v
    rw [← hk, ← mul_smul, mul_assoc, mul_comm (φ v), hφ, mul_one]

def gen (p : ℕ) (h : Bundle.supported p) : SU4.H G p := (integralEquiv h).symm 1

theorem coeff_gen (h : Bundle.supported p) : coeff p (gen p h) = 1 := by
  unfold coeff weight
  rw [dite_eq_left h]
  exact (integralEquiv h).apply_symm_apply 1

theorem gen_spec (h : Bundle.supported p) : Generates (gen p h) :=
  gen_of_unit h _ _ (coeff_gen h)

theorem test₈ (a : SU4.H G 3) (b : SU4.H G 5) :
    test 3 (3+5) (delta (3+5) (cup a b)) = coeff 3 a * coeff 5 b := by
  rw [delta₈, map_add, map_zsmul, test_LR]
  rw [test_LR 3 b a]
  simp

theorem smul_cup (a : SU4.H Y p) (b : SU4.H Y q) (i : ℤ) :
    cup (i • a) b = i • cup a b := by simpa using cup_zsmul a b i 1

/-- In bidegree (8,7) only the term with both lower classes on the left survives. -/
theorem test₁₅ (a : SU4.H G 3) (b : SU4.H G 5) (c : SU4.H G 7) :
    test 8 (3+5+7) (delta (3+5+7) (cup (cup a b) c)) =
      coeff (3+5) (cup a b) * coeff 7 c := by
  have h₈ : SU4.pull multiply (3+5) (cup a b) = cup (L a) (R b) +
      (-1 : ℤ) • cup (p := 5) (q := 3) (L b) (R a) + R (cup a b) + L (cup a b) :=
    sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (delta₈ a b))
  have h₇ : SU4.pull multiply 7 c = L c + R c := axisTests.seven.primitive (by decide) _
  change test 8 (3+5+7) (SU4.pull multiply (3+5+7) (cup (cup a b) c) -
    L (cup (cup a b) c) - R (cup (cup a b) c)) = _
  rw [pullCup,h₈,h₇]
  simp only [add_cup, cup_add, LL, RR, map_add, map_sub]
  rw [smul_cup, smul_cup, commute (R (cup a b)) (L c),
    commute (cup (L a) (R b)) (L c), commute (cup (L b) (R a)) (L c),
    assoc (L a) (R b) (R c), assoc (L b) (R a) (R c)]
  simp only [cast_eq, map_zsmul, RR]
  rw [assoc' (L c) (L a) (R b), assoc' (L c) (L b) (R a)]
  simp only [cast_eq, LL, test_LR]
  rw [test_LR 8 (cup c a) b, test_LR 8 (cup c b) a, test_LR 8 c (cup a b),
    test_LR 8 a (cup b c), test_LR 8 b (cup a c)]
  norm_num

theorem top (a : SU4.H G 3) (b : SU4.H G 5) (c : SU4.H G 7)
    (ha : coeff 3 a = 1) (hb : coeff 5 b = 1) (hc : coeff 7 c = 1) :
    Generates (cup (cup a b) c) := by
  have h : Bundle.supported (3+5) := by unfold Bundle.supported; decide
  have hab : Generates (cup a b) :=
    gen_of_unit h _ ((test 3 _).comp (delta _)) (by
      rw [AddMonoidHom.comp_apply, test₈, ha, hb, mul_one])
  obtain ⟨k,hk⟩ := hab.2 (gen _ h)
  have hu := congrArg (coeff (3+5)) hk
  dsimp only at hu
  rw [map_zsmul, coeff_gen] at hu
  apply gen_of_unit (by unfold Bundle.supported; decide) _ (k • (test 8 _).comp (delta _))
  rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, test₁₅, hc, mul_one]
  exact hu

end SU4.Products

namespace SU4
open Products

/-- Integral generators in degrees 3, 5 and 7 whose cup product generates degree 15. -/
def generators : Generators where
  x3 := gen 3 (by unfold Bundle.supported; decide)
  x5 := gen 5 (by unfold Bundle.supported; decide)
  x7 := gen 7 (by unfold Bundle.supported; decide)
  gen3 := gen_spec _
  gen5 := gen_spec _
  gen7 := gen_spec _
  top := Products.top _ _ _ (coeff_gen _) (coeff_gen _) (coeff_gen _)


end SU4
