module

public import SU4.Primary
public import SU4.LoopBound
public import TauCeti.Topology.MappingSpace.FreeLoop

/-!
# Cohomology suspension and an integral degree-four class on the loop space

Slanting the pullback by evaluation defines σ. Evaluation on the distinguished
slice is constant, so the slant determines the entire pullback in odd degrees.
Writing u, v, w for the suspensions of the three generators, the primary square
calculation implies u² − v is twice an integral class. The construction uses
reduction on the product and then takes an integral slant product.

We also record the effect of pointwise multiplication and of arbitrary
self-maps. To act on based loops, divide the output on the right by f(1).
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory TauCeti
attribute [local instance 1100] ModuleCat.instLinear Prod.instModule

namespace SU4.Loops
open Rotation

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {m : ℕ}

abbrev Cylinder (Y : Type) := ↥S₁ × Y

def along (g : C(Y,Z)) : C(Cylinder Y,Cylinder Z) :=
  (ContinuousMap.id _).prodMap g

def slice (g : C(Y,Z)) : C(Y,Cylinder Z) :=
  ⟨fun y => (point,g y),by fun_prop⟩

def slant (Y : Type) [TopologicalSpace Y] (m : ℕ) : H (Cylinder Y) (m+1) →+ H Y m where
  toFun x := (Compare.equiv ℤ Y m).symm (E Y m (Compare.equiv ℤ (Cylinder Y) (m+1) x)).2
  map_zero' := by erw [map_zero,map_zero]; exact map_zero _
  map_add' _ _ := by erw [map_add,map_add]; exact map_add _ _ _

theorem decompose (g : C(Y,Z)) (x : H (Cylinder Z) (m+1)) :
    E Y m (Compare.equiv ℤ (Cylinder Y) (m+1) (pull (along g) (m+1) x)) =
      (Compare.equiv ℤ Y (m+1) (pull (slice g) (m+1) x),
        Compare.equiv ℤ Y m (pull g m (slant Z m x))) := by
  unfold pull
  rw [Compare.natural,Compare.natural,Compare.natural]
  let φ := Compare.equiv ℤ (Cylinder Z) (m+1) x
  have h := TopCat.singularCohomologySphereProdSlantEquiv_singularCohomologyMap_tensorHom
    (d := 0) Rotation.U (𝟙 S₁) (TopCat.ofHom g) point m φ
  rw [CategoryTheory.Functor.map_id,ModuleCat.id_apply] at h
  have hs : Compare.equiv ℤ Z m (slant Z m x) = (E Z m φ).2 :=
    (Compare.equiv ℤ Z m).apply_symm_apply _
  rw [hs]
  unfold E
  erw [TopCat.singularCohomologySphereProdSlantEquiv_apply Rotation.U (TopCat.of Z) point m φ]
  exact h

theorem slant_natural (g : C(Y,Z)) (x : H (Cylinder Z) (m+1)) :
    slant Y m (pull (along g) (m+1) x) = pull g m (slant Z m x) :=
  (Compare.equiv ℤ Y m).symm_apply_eq.mpr (congrArg Prod.snd (decompose g x))

theorem eq_suspend {x : H (Cylinder Y) (m+1)}
    (hx : pull (slice (ContinuousMap.id Y)) (m+1) x = 0) :
    x = cast (congrArg (H (Cylinder Y)) (Nat.add_comm 1 m)) (suspend (slant Y m x)) := by
  apply (Compare.equiv ℤ _ _).injective
  apply (E Y m).injective
  rw [suspension]
  have h := decompose (ContinuousMap.id Y) x
  rw [hx,map_zero,pull_id,show along (ContinuousMap.id Y) = ContinuousMap.id _ from rfl,
    pull_id] at h
  exact h

def ev : C(Cylinder Ω,G) where
  toFun x := ((basedMapCircleOneHomeomorphPath (1 : G)).symm x.2).val
    (sphereOneIsoCircleUnlifted.hom x.1)
  continuous_toFun := by fun_prop

theorem ev_point (γ : Ω) : ev (point,γ) = 1 := by
  change ((basedMapCircleOneHomeomorphPath (1 : G)).symm γ).val
    (sphereOneIsoCircleUnlifted.hom (sphereOneIsoCircleUnlifted.inv (1 : Circle))) = _
  rw [Iso.inv_hom_id_apply]
  exact ((basedMapCircleOneHomeomorphPath (1 : G)).symm γ).property

def adj (F : C(Cylinder Y,G)) (h : ∀ y, F (point,y) = 1) : C(Y,Ω) where
  toFun y := basedMapCircleOneHomeomorphPath (1 : G)
    ⟨⟨fun z => F (sphereOneIsoCircleUnlifted.inv z,y),by fun_prop⟩,h y⟩
  continuous_toFun := by
    apply (basedMapCircleOneHomeomorphPath (1 : G)).continuous.comp
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    unfold Function.uncurry
    simp only [ContinuousMap.coe_mk]
    fun_prop

theorem ev_adj (F : C(Cylinder Y,G)) (h : ∀ y, F (point,y) = 1) :
    ev.comp (along (adj F h)) = F := by
  ext ⟨z,y⟩ : 1
  simp [ev,along,adj]

def σ (m : ℕ) : H G (m+1) →+ H Ω m :=
  (slant Ω m).comp (pull ev (m+1))

theorem pull_σ (g : C(Y,Ω)) (x : H G (m+1)) :
    pull g m (σ m x) = slant Y m (pull (ev.comp (along g)) (m+1) x) := by
  rw [pull_comp,slant_natural]
  rfl

theorem ev_suspends (hm : Even m) (x : H G (m+1)) : pull ev (m+1) x =
    cast (congrArg (H (Cylinder Ω)) (Nat.add_comm 1 m)) (suspend (σ m x)) := by
  apply eq_suspend
  rw [← pull_comp]
  have he : ev.comp (slice (ContinuousMap.id Ω)) = ContinuousMap.const Ω (1 : G) :=
    ContinuousMap.ext ev_point
  rw [he,pull_const_odd (hm.add_one)]

theorem unsuspend (b : H Y m) :
    slant Y m (cast (congrArg (H (Cylinder Y)) (Nat.add_comm 1 m)) (suspend b)) = b :=
  (Compare.equiv ℤ Y m).symm_apply_eq.mpr (congrArg Prod.snd (suspension b))

def u := σ 2 generators.x3
def v := σ 4 generators.x5
def w := σ 6 generators.x7

def square {Y : Type} [TopologicalSpace Y] (x : H Y 2) : H Y 4 :=
  Cohomology.cup (p := 2) (q := 2) x x

theorem ev_three : pull ev 3 generators.x3 = suspend u := ev_suspends (m:=2) (by decide) _
theorem ev_five : pull ev 5 generators.x5 = suspend v := ev_suspends (m:=4) (by decide) _

theorem square_relation : ρ 2 (Cylinder Ω) 5 (suspend (square u)) =
    ρ 2 (Cylinder Ω) 5 (suspend v) := by
  have hs := congrArg (Cohomology.pull K (singMap ev) 5) (squareHit generators)
  rw [← Square.natural, ← Cohomology.reduce_pull, ← Cohomology.reduce_pull] at hs
  change Square.sq2 _ (ρ 2 _ 3 (pull ev 3 generators.x3)) =
    ρ 2 _ 5 (pull ev 5 generators.x5) at hs
  rw [ev_three,ev_five,cartan_suspend] at hs
  exact hs

theorem half_exists : ∃ y : H Ω 4, square u - v = (2 : ℤ) • y := by
  have he : ρ 2 (Cylinder Ω) 5 (suspend (square u) - suspend v) = 0 := by
    rw [map_sub,square_relation,sub_self]
  obtain ⟨c,hc⟩ := (Cohomology.reduce_eq_zero (by decide : 2 ≠ 0) _).mp he
  refine ⟨slant Ω 4 c,?_⟩
  have he' := congrArg (slant Ω 4) hc
  rw [map_sub,map_zsmul] at he'
  have h (b : H Ω 4) : slant Ω 4 (suspend b) = b := unsuspend b
  rw [h,h] at he'
  exact he'

def β : C(CP 3,Ω) :=
  adj family (by
    intro y
    change j 3 (sphereOneIsoCircleUnlifted.hom (sphereOneIsoCircleUnlifted.inv (1 : Circle)), y) = _
    rw [Iso.inv_hom_id_apply,j_one])

theorem ev_β : ev.comp (along β) = family := ev_adj _ _

theorem σ_β (x : H G (m+1)) :
    pull β m (σ m x) = slant (CP 3) m (pull family (m+1) x) := by
  rw [pull_σ,ev_β]

theorem primitive {q : ℕ} (h : DetectedOnAxes q) (ho : Odd q) (a b : C(Y,G)) (x : H G q) :
    pull (a*b) q x = pull a q x + pull b q x := by
  change pull (multiply.comp (a.prodMk b)) q x = _
  rw [pull_comp, h.primitive ho, map_add, ← pull_comp, ← pull_comp]
  rfl

def product (a b : C(Y,Ω)) : C(Y,Ω) :=
  adj (ev.comp (along a) * ev.comp (along b)) (by
    intro y
    change ev (point,a y) * ev (point,b y) = 1
    rw [ev_point,ev_point,mul_one])

theorem product_σ (h : DetectedOnAxes (m+1)) (hm : Even m) (a b : C(Y,Ω)) (x : H G (m+1)) :
    pull (product a b) m (σ m x) = pull a m (σ m x) + pull b m (σ m x) := by
  rw [pull_σ,pull_σ,pull_σ,product,ev_adj,primitive h hm.add_one,map_add]

def act (f : Self) : C(Ω,Ω) :=
  adj (f.comp ev * ContinuousMap.const _ (f 1)⁻¹) (by
    intro γ
    change f (ev (point,γ)) * (f 1)⁻¹ = 1
    rw [ev_point,mul_inv_cancel])

theorem act_σ (h : DetectedOnAxes (m+1)) (hm : Even m) (f : Self) (x : H G (m+1)) :
    pull (act f) m (σ m x) = σ m (pull f (m+1) x) := by
  rw [pull_σ,act,ev_adj,primitive h hm.add_one,pull_const_odd hm.add_one,add_zero,pull_comp]
  rfl

end SU4.Loops
