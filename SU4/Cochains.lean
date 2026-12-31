module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
Cohomology of simplicial sets. We use functions on all simplices,
including degenerate ones. Specializing to mathlib's singular simplicial set
and taking `R = ℤ` gives integral singular cohomology.
-/
@[expose] public section
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial

namespace SU4.Cohomology

abbrev Cochain (R : Type) (X : SSet.{0}) (n : ℕ) := X _⦋n⦌ → R

variable {R : Type} [CommRing R] {X Y Z : SSet.{0}} {n : ℕ}

/-- Alternating coboundary over R. -/
def d (R : Type) [CommRing R] (X : SSet.{0}) (n : ℕ) : Cochain R X n →+ Cochain R X (n + 1) where
  toFun a x := ∑ i : Fin (n + 2), (-1 : R) ^ i.val * a (X.δ i x)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add, Finset.sum_add_distrib]

theorem d_apply (a : Cochain R X n) (x : X _⦋n+1⦌) :
    d R X n a x = ∑ i : Fin (n + 2), (-1 : R) ^ i.val * a (X.δ i x) := rfl

/-- Pair the two orders of deleting two vertices. -/
theorem d_d (a : Cochain R X n) : d R X (n + 1) (d R X n a) = 0 := by
  funext x
  simp only [d_apply, Finset.mul_sum, Pi.zero_apply, ← Finset.sum_product',
    Finset.univ_product_univ]
  let S := Finset.univ.filter (fun ij : Fin (n+3) × Fin (n+2) => ij.1.val ≤ ij.2.val)
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ij h =>
    (ij.2.succ, ij.1.castLT (lt_of_le_of_lt (Finset.mem_filter.mp h).2 ij.2.isLt)))
      ?_ ?_ ?_ ?_
  · intro ij h
    simp [S] at h ⊢
    omega
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castLT] at h ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp [S] at h
    refine ⟨(j.castSucc, ⟨i.val-1, by omega⟩), by simp [S]; omega, ?_⟩
    exact Prod.ext (Fin.ext (by simp; omega)) rfl
  · rintro ⟨i,j⟩ h
    have hij : i ≤ j.castSucc := (Finset.mem_filter.mp h).2
    dsimp only
    rw [← SSet.δ_comp_δ''_apply hij x]
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

abbrev Cycles (R : Type) [CommRing R] (X : SSet.{0}) (n : ℕ) := (d R X n).ker

def coboundary (R : Type) [CommRing R] (X : SSet.{0}) (n : ℕ) : Cochain R X n →+ Cycles R X (n+1) :=
  (d R X n).codRestrict _ d_d

def boundaries (R : Type) [CommRing R] (X : SSet.{0}) (n : ℕ) : AddSubgroup (Cycles R X n) :=
  match n with
  | 0 => ⊥
  | n+1 => (coboundary R X n).range

abbrev H (R : Type) [CommRing R] (X : SSet.{0}) (n : ℕ) := Cycles R X n ⧸ boundaries R X n
abbrev ofCycle (R : Type) [CommRing R] (X : SSet.{0}) (n : ℕ) := QuotientAddGroup.mk' (boundaries R X n)

theorem exists_cycle (a : H R X n) : ∃ c : Cycles R X n, ofCycle R X n c = a :=
  QuotientAddGroup.mk'_surjective _ a

def pre (R : Type) [CommRing R] (f : X ⟶ Y) (n : ℕ) : Cochain R Y n →+ Cochain R X n where
  toFun a x := a (f.app _ x)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem d_pre (f : X ⟶ Y) (a : Cochain R Y n) :
    d R X n (pre R f n a) = pre R f (n+1) (d R Y n a) := by
  funext x
  simp [d_apply, pre, SSet.δ_naturality_apply]

def pullCycle (R : Type) [CommRing R] (f : X ⟶ Y) (n : ℕ) : Cycles R Y n →+ Cycles R X n :=
  ((pre R f n).comp (Cycles R Y n).subtype).codRestrict _ fun a => by
    change d R X n (pre R f n a.val) = 0
    rw [d_pre, show d R Y n a.val = 0 from a.property, map_zero]

theorem pull_boundaries (R : Type) [CommRing R] (f : X ⟶ Y) (n : ℕ) :
    boundaries R Y n ≤ (boundaries R X n).comap (pullCycle R f n) := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨a,rfl⟩
    exact ⟨pre R f n a, Subtype.ext (d_pre f a)⟩

def pull (R : Type) [CommRing R] (f : X ⟶ Y) (n : ℕ) : H R Y n →+ H R X n :=
  QuotientAddGroup.map _ _ _ (pull_boundaries R f n)

theorem pull_ofCycle (f : X ⟶ Y) (a : Cycles R Y n) :
    pull R f n (ofCycle R Y n a) = ofCycle R X n (pullCycle R f n a) := rfl

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : H R Z n) :
    pull R (f ≫ g) n a = pull R f n (pull R g n a) := by
  obtain ⟨c,rfl⟩ := exists_cycle a
  rfl

theorem pull_id (a : H R X n) : pull R (𝟙 X) n a = a := by
  obtain ⟨c,rfl⟩ := exists_cycle a
  rfl

end SU4.Cohomology

namespace SU4

abbrev Sing (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) := Cohomology.H ℤ (Sing X) n

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

def singMap (f : C(X,Y)) : Sing X ⟶ Sing Y :=
  TopCat.toSSet.map (TopCat.ofHom f)

def pull (f : C(X,Y)) (n : ℕ) : H Y n →+ H X n := Cohomology.pull ℤ (singMap f) n

theorem pull_comp (g : C(Y,Z)) (f : C(X,Y)) (x : H Z n) :
    pull (g.comp f) n x = pull f n (pull g n x) := by
  unfold pull singMap
  rw [← Cohomology.pull_comp, ← Functor.map_comp]
  rfl

@[simp] theorem pull_id (x : H X n) : pull (ContinuousMap.id X) n x = x := by
  change Cohomology.pull ℤ (TopCat.toSSet.map (𝟙 (TopCat.of X))) n x = x
  rw [CategoryTheory.Functor.map_id, Cohomology.pull_id]

end SU4
