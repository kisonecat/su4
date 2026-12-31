module

public import SU4.Degree
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Category.Grp.Colimits

/-!
Compare cochains with morphisms from mathlib's integral chain complex,
then dualize the chain homotopy produced by a continuous homotopy.
-/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace SU4.Cohomology
abbrev A := AddCommGrpCat.of ℤ
variable {X Y : SSet.{0}} {n : ℕ}

open Preadditive

def atOne : (A ⟶ A) →+ ℤ where
  toFun f := f.hom 1
  map_zero' := rfl
  map_add' _ _ := rfl

def read (X : SSet.{0}) (n : ℕ) : ((X.chainComplex A).X n ⟶ A) →+ Cochain ℤ X n where
  toFun f x := atOne (X.ιChainComplex x ≫ f)
  map_zero' := by funext x; rw [comp_zero,map_zero]; rfl
  map_add' f g := by funext x; rw [comp_add,map_add]; rfl

theorem read_injective : Function.Injective (read X n) := by
  intro f g h
  apply SSet.chainComplex_hom_ext
  intro x
  apply AddCommGrpCat.hom_ext
  exact AddMonoidHom.ext_int (congrFun h x)

def extend (a : Cochain ℤ X n) : (X.chainComplex A).X n ⟶ A :=
  Cofan.IsColimit.desc (X.isColimitChainComplexXCofan A n)
    (fun x => AddCommGrpCat.ofHom (AddMonoidHom.mulRight (a x)))

theorem read_extend (a : Cochain ℤ X n) : read X n (extend a) = a := by
  funext x
  have e : X.ιChainComplex x ≫ extend a =
      AddCommGrpCat.ofHom (AddMonoidHom.mulRight (a x)) :=
    Cofan.IsColimit.fac (X.isColimitChainComplexXCofan A n)
      (fun y => AddCommGrpCat.ofHom (AddMonoidHom.mulRight (a y))) x
  change atOne (X.ιChainComplex x ≫ extend a) = a x
  rw [e]
  exact one_mul _

theorem read_d (u : (X.chainComplex A).X n ⟶ A) :
    read X (n+1) ((X.chainComplex A).d (n+1) n ≫ u) = d ℤ X n (read X n u) := by
  funext x
  change atOne (X.ιChainComplex x ≫ _ ≫ u) = _
  rw [SSet.ιChainComplex_d_assoc, sum_comp, map_sum, d_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_comp, map_zsmul, zsmul_eq_mul, Int.cast_id]
  rfl

theorem read_map (f : X ⟶ Y) (u : (Y.chainComplex A).X n ⟶ A) :
    read X n ((SSet.chainComplexMap f A).f n ≫ u) = pre ℤ f n (read Y n u) := by
  funext x
  change atOne (X.ιChainComplex x ≫ _ ≫ u) = _
  rw [SSet.ι_chainComplexMap_f_assoc]
  rfl

theorem pull_homotopy {f g : X ⟶ Y} (h : SSet.Homotopy f g) (x : H ℤ Y n) :
    pull ℤ f n x = pull ℤ g n x := by
  obtain ⟨a,rfl⟩ := exists_cycle x
  have closed : (Y.chainComplex A).d (n+1) n ≫ extend a.val = 0 := by
    apply read_injective
    rw [read_d,read_extend,map_zero]
    exact a.property
  let K := h.chainComplexMap A
  have e := congrArg (fun t => read X n (t ≫ extend a.val)) (K.comm n)
  rw [add_comp,add_comp,prevD_eq _ (ComplexShape.down_mk (n+1) n rfl),
      Category.assoc, closed, comp_zero, add_zero, map_add, read_map, read_map, read_extend] at e
  rw [pull_ofCycle,pull_ofCycle]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  cases n with
  | zero =>
    rw [dNext_eq_zero _ _ (by decide), zero_comp, map_zero, zero_add] at e
    exact sub_eq_zero.mpr (Subtype.ext e)
  | succ n =>
    rw [dNext_eq _ (ComplexShape.down_mk (n+1) n rfl), Category.assoc, read_d] at e
    refine ⟨read X n (K.hom n (n+1) ≫ extend a.val),Subtype.ext ?_⟩
    exact (eq_sub_iff_add_eq.mpr e.symm)

end SU4.Cohomology

namespace SU4

theorem pull_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (h : f.Homotopic g) {n : ℕ} (x : H Y n) :
    pull f n x = pull g n x := by
  obtain ⟨F⟩ := h
  have h' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := F
  exact Cohomology.pull_homotopy h'.toSSet x

theorem HasMultiplier.homotopic {X : Type} [TopologicalSpace X]
    {f g : C(X,X)} {n : ℕ} {k : ℤ} (hf : HasMultiplier f n k) (h : f.Homotopic g) :
    HasMultiplier g n k := by
  obtain ⟨x,hx,he⟩ := hf
  exact ⟨x,hx,(pull_homotopic h x).symm.trans he⟩

theorem HasDegree.homotopic {f g : Self} {d : ℤ}
    (hf : HasDegree f d) (h : f.Homotopic g) : HasDegree g d :=
  HasMultiplier.homotopic hf h

end SU4
