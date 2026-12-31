module

public import SU4.Square

/-!
# Sq² on degree-four classes

We use the alternating intervals formula for cup-i in characteristic two.
For each increasing sequence of i+1 cuts of the ordered vertices, give
the even intervals to the first cochain and the odd ones to the second,
sharing each cut vertex. Only faces of the required dimensions contribute.
Cup-three supplies the homotopy for additivity.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace SU4.Square4
open Cohomology Square

variable {X Y : SSet.{0}}

def cupOne44 (a : C₂ X 4) (b : C₂ X 4) : C₂ X 7 :=
  fun x => a (X.δ 1 (X.δ 2 (X.δ 3 x))) * b (X.δ 5 (X.δ 6 (X.δ 7 x))) +
    a (X.δ 2 (X.δ 3 (X.δ 4 x))) * b (X.δ 0 (X.δ 6 (X.δ 7 x))) +
    a (X.δ 3 (X.δ 4 (X.δ 5 x))) * b (X.δ 0 (X.δ 1 (X.δ 7 x))) +
    a (X.δ 4 (X.δ 5 (X.δ 6 x))) * b (X.δ 0 (X.δ 1 (X.δ 2 x)))

def cupTwo44 (a : C₂ X 4) (b : C₂ X 4) : C₂ X 6 :=
  fun x => a (X.δ 5 (X.δ 6 x)) * b (X.δ 2 (X.δ 3 x)) +
    a (X.δ 1 (X.δ 6 x)) * b (X.δ 3 (X.δ 4 x)) +
    a (X.δ 1 (X.δ 2 x)) * b (X.δ 4 (X.δ 5 x)) +
    a (X.δ 5 (X.δ 6 x)) * b (X.δ 0 (X.δ 3 x)) +
    a (X.δ 2 (X.δ 6 x)) * b (X.δ 0 (X.δ 4 x)) +
    a (X.δ 2 (X.δ 3 x)) * b (X.δ 0 (X.δ 5 x)) +
    a (X.δ 5 (X.δ 6 x)) * b (X.δ 0 (X.δ 1 x)) +
    a (X.δ 3 (X.δ 6 x)) * b (X.δ 0 (X.δ 1 x)) +
    a (X.δ 3 (X.δ 4 x)) * b (X.δ 0 (X.δ 1 x))

def cupTwo45 (a : C₂ X 4) (b : C₂ X 5) : C₂ X 7 :=
  fun x => a (X.δ 5 (X.δ 6 (X.δ 7 x))) * b (X.δ 2 (X.δ 3 x)) +
    a (X.δ 1 (X.δ 6 (X.δ 7 x))) * b (X.δ 3 (X.δ 4 x)) +
    a (X.δ 1 (X.δ 2 (X.δ 7 x))) * b (X.δ 4 (X.δ 5 x)) +
    a (X.δ 1 (X.δ 2 (X.δ 3 x))) * b (X.δ 5 (X.δ 6 x)) +
    a (X.δ 5 (X.δ 6 (X.δ 7 x))) * b (X.δ 0 (X.δ 3 x)) +
    a (X.δ 2 (X.δ 6 (X.δ 7 x))) * b (X.δ 0 (X.δ 4 x)) +
    a (X.δ 2 (X.δ 3 (X.δ 7 x))) * b (X.δ 0 (X.δ 5 x)) +
    a (X.δ 2 (X.δ 3 (X.δ 4 x))) * b (X.δ 0 (X.δ 6 x)) +
    a (X.δ 5 (X.δ 6 (X.δ 7 x))) * b (X.δ 0 (X.δ 1 x)) +
    a (X.δ 3 (X.δ 6 (X.δ 7 x))) * b (X.δ 0 (X.δ 1 x)) +
    a (X.δ 3 (X.δ 4 (X.δ 7 x))) * b (X.δ 0 (X.δ 1 x)) +
    a (X.δ 3 (X.δ 4 (X.δ 5 x))) * b (X.δ 0 (X.δ 1 x))

def cupTwo54 (a : C₂ X 5) (b : C₂ X 4) : C₂ X 7 :=
  fun x => a (X.δ 6 (X.δ 7 x)) * b (X.δ 2 (X.δ 3 (X.δ 4 x))) +
    a (X.δ 1 (X.δ 7 x)) * b (X.δ 3 (X.δ 4 (X.δ 5 x))) +
    a (X.δ 1 (X.δ 2 x)) * b (X.δ 4 (X.δ 5 (X.δ 6 x))) +
    a (X.δ 6 (X.δ 7 x)) * b (X.δ 0 (X.δ 3 (X.δ 4 x))) +
    a (X.δ 2 (X.δ 7 x)) * b (X.δ 0 (X.δ 4 (X.δ 5 x))) +
    a (X.δ 2 (X.δ 3 x)) * b (X.δ 0 (X.δ 5 (X.δ 6 x))) +
    a (X.δ 6 (X.δ 7 x)) * b (X.δ 0 (X.δ 1 (X.δ 4 x))) +
    a (X.δ 3 (X.δ 7 x)) * b (X.δ 0 (X.δ 1 (X.δ 5 x))) +
    a (X.δ 3 (X.δ 4 x)) * b (X.δ 0 (X.δ 1 (X.δ 6 x))) +
    a (X.δ 6 (X.δ 7 x)) * b (X.δ 0 (X.δ 1 (X.δ 2 x))) +
    a (X.δ 4 (X.δ 7 x)) * b (X.δ 0 (X.δ 1 (X.δ 2 x))) +
    a (X.δ 4 (X.δ 5 x)) * b (X.δ 0 (X.δ 1 (X.δ 2 x)))

def cupTwo35 (a : C₂ X 3) (b : C₂ X 5) : C₂ X 6 :=
  fun x => a (X.δ 4 (X.δ 5 (X.δ 6 x))) * b (X.δ 2 x) +
    a (X.δ 1 (X.δ 5 (X.δ 6 x))) * b (X.δ 3 x) +
    a (X.δ 1 (X.δ 2 (X.δ 6 x))) * b (X.δ 4 x) +
    a (X.δ 1 (X.δ 2 (X.δ 3 x))) * b (X.δ 5 x) +
    a (X.δ 4 (X.δ 5 (X.δ 6 x))) * b (X.δ 0 x) +
    a (X.δ 2 (X.δ 5 (X.δ 6 x))) * b (X.δ 0 x) +
    a (X.δ 2 (X.δ 3 (X.δ 6 x))) * b (X.δ 0 x) +
    a (X.δ 2 (X.δ 3 (X.δ 4 x))) * b (X.δ 0 x)

def cupThree44 (a : C₂ X 4) (b : C₂ X 4) : C₂ X 5 :=
  fun x => a (X.δ 3 x) * b (X.δ 5 x) +
    a (X.δ 4 x) * b (X.δ 2 x) +
    a (X.δ 1 x) * b (X.δ 5 x) +
    a (X.δ 1 x) * b (X.δ 3 x) +
    a (X.δ 4 x) * b (X.δ 0 x) +
    a (X.δ 2 x) * b (X.δ 0 x)

def cupThree54 (a : C₂ X 5) (b : C₂ X 4) : C₂ X 6 :=
  fun x => a (X.δ 3 x) * b (X.δ 5 (X.δ 6 x)) +
    a (X.δ 4 x) * b (X.δ 2 (X.δ 6 x)) +
    a (X.δ 5 x) * b (X.δ 2 (X.δ 3 x)) +
    a (X.δ 1 x) * b (X.δ 5 (X.δ 6 x)) +
    a (X.δ 1 x) * b (X.δ 3 (X.δ 6 x)) +
    a (X.δ 1 x) * b (X.δ 3 (X.δ 4 x)) +
    a (X.δ 4 x) * b (X.δ 0 (X.δ 6 x)) +
    a (X.δ 5 x) * b (X.δ 0 (X.δ 3 x)) +
    a (X.δ 2 x) * b (X.δ 0 (X.δ 6 x)) +
    a (X.δ 2 x) * b (X.δ 0 (X.δ 4 x)) +
    a (X.δ 5 x) * b (X.δ 0 (X.δ 1 x)) +
    a (X.δ 3 x) * b (X.δ 0 (X.δ 1 x))

def cupThree45 (a : C₂ X 4) (b : C₂ X 5) : C₂ X 6 :=
  fun x => a (X.δ 3 (X.δ 4 x)) * b (X.δ 6 x) +
    a (X.δ 4 (X.δ 5 x)) * b (X.δ 2 x) +
    a (X.δ 1 (X.δ 4 x)) * b (X.δ 6 x) +
    a (X.δ 1 (X.δ 5 x)) * b (X.δ 3 x) +
    a (X.δ 1 (X.δ 2 x)) * b (X.δ 6 x) +
    a (X.δ 1 (X.δ 2 x)) * b (X.δ 4 x) +
    a (X.δ 4 (X.δ 5 x)) * b (X.δ 0 x) +
    a (X.δ 2 (X.δ 5 x)) * b (X.δ 0 x) +
    a (X.δ 2 (X.δ 3 x)) * b (X.δ 0 x)

set_option maxHeartbeats 1200000 in
theorem d_cupTwo44 (a : C₂ X 4) (b : C₂ X 4) :
    d (ZMod 2) X 6 (cupTwo44 a b) =
      cupTwo54 (d (ZMod 2) X 4 a) b + cupTwo45 a (d (ZMod 2) X 4 b) +
      cupOne44 a b + cupOne44 b a := by
  funext x
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.add_apply,
    cupTwo44, cupTwo54, cupTwo45, cupOne44, reorder]
  grind

set_option maxHeartbeats 1200000 in
theorem d_cupTwo34 (a : C₂ X 3) (b : C₂ X 4) :
    d (ZMod 2) X 5 (cupTwo34 a b) =
      cupTwo44 (d (ZMod 2) X 3 a) b + cupTwo35 a (d (ZMod 2) X 4 b) +
      cupOne34 a b + cupOne43 b a := by
  funext x
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.add_apply,
    cupTwo34, cupTwo44, cupTwo35, cupOne34, cupOne43, reorder]
  grind

set_option maxHeartbeats 1200000 in
theorem d_cupThree44 (a : C₂ X 4) (b : C₂ X 4) :
    d (ZMod 2) X 5 (cupThree44 a b) =
      cupThree54 (d (ZMod 2) X 4 a) b + cupThree45 a (d (ZMod 2) X 4 b) +
      cupTwo44 a b + cupTwo44 b a := by
  funext x
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.add_apply,
    cupThree44, cupThree54, cupThree45, cupTwo44, reorder]
  grind

def onCycles (a : Cycles (ZMod 2) X 4) : Cycles (ZMod 2) X 6 :=
  ⟨cupTwo44 a.val a.val, by
    have e : d (ZMod 2) X 4 a.val = 0 := a.property
    change d (ZMod 2) X 6 _ = 0
    rw [d_cupTwo44,e]
    funext x
    simp [cupTwo54,cupTwo45]
    grind⟩

def classOf (a : Cycles (ZMod 2) X 4) : Cohomology.H (ZMod 2) X 6 :=
  ofCycle (ZMod 2) X 6 (onCycles a)

/-- The square of a coboundary is the coboundary of h ∪₂ dh + h ∪₁ h. -/
theorem classOf_boundary (h : C₂ X 3) : classOf (coboundary (ZMod 2) X 3 h) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨cupTwo34 h (d (ZMod 2) X 3 h) + cupOne33 h h, Subtype.ext ?_⟩
  change d (ZMod 2) X 5 _ = cupTwo44 (d (ZMod 2) X 3 h) (d (ZMod 2) X 3 h)
  rw [map_add,d_cupTwo34,d_d,formula33]
  funext x
  simp [cupTwo35]
  grind

theorem classOf_add (a b : Cycles (ZMod 2) X 4) :
    classOf (a+b) = classOf a + classOf b := by
  unfold classOf
  rw [← map_add]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨cupThree44 a.val b.val, Subtype.ext ?_⟩
  change d (ZMod 2) X 5 _ =
    cupTwo44 (a.val+b.val) (a.val+b.val) - (cupTwo44 a.val a.val + cupTwo44 b.val b.val)
  rw [d_cupThree44, show d (ZMod 2) X 4 a.val = 0 from a.property,
      show d (ZMod 2) X 4 b.val = 0 from b.property]
  funext x
  simp [cupThree54,cupThree45,cupTwo44]
  grind

def fromCycles (X : SSet.{0}) : Cycles (ZMod 2) X 4 →+ Cohomology.H (ZMod 2) X 6 :=
  AddMonoidHom.mk' classOf classOf_add

/-- The Steenrod square Sq² in degree 4 on simplicial sets. -/
def sq2 (X : SSet.{0}) : Cohomology.H (ZMod 2) X 4 →+ Cohomology.H (ZMod 2) X 6 :=
  QuotientAddGroup.lift _ (fromCycles X) (by
    rintro _ ⟨h,rfl⟩
    exact classOf_boundary h)

theorem natural (f : X ⟶ Y) (a : Cohomology.H (ZMod 2) Y 4) :
    sq2 X (Cohomology.pull (ZMod 2) f 4 a) =
      Cohomology.pull (ZMod 2) f 6 (sq2 Y a) := by
  obtain ⟨c,rfl⟩ := exists_cycle a
  change ofCycle (ZMod 2) X 6 (onCycles (pullCycle (ZMod 2) f 4 c)) =
    ofCycle (ZMod 2) X 6 (pullCycle (ZMod 2) f 6 (onCycles c))
  congr 1
  apply Subtype.ext
  funext x
  simp [onCycles, pullCycle, pre, cupTwo44, SSet.δ_naturality_apply]

end SU4.Square4
