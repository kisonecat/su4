module

public import SU4.Reduction

/-!
The square Sq² on a degree-three class. Over ℤ/2 all signs disappear.
The faces in the cup-one formula are [0,…,i,i+q,…,p+q−1] and [i,…,i+q].
-/
@[expose] public section
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace SU4.Square
open Cohomology

variable {X Y : SSet.{0}} {n : ℕ}
abbrev C₂ (X : SSet.{0}) (n : ℕ) := Cochain (ZMod 2) X n

theorem reorder {a : Fin (n+2)} {b : Fin (n+3)} (x : X _⦋n+2⦌)
    (h : b ≤ a.castSucc) :
    X.δ a (X.δ b x) =
      X.δ (b.castLT (Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp h) a.isLt)) (X.δ a.succ x) :=
  (SSet.δ_comp_δ''_apply h x).symm

def cupOne33 (a : C₂ X 3) (b : C₂ X 3) : C₂ X 5 :=
  fun x => a (X.δ 1 (X.δ 2 x)) * b (X.δ 4 (X.δ 5 x)) +
    a (X.δ 2 (X.δ 3 x)) * b (X.δ 0 (X.δ 5 x)) +
    a (X.δ 3 (X.δ 4 x)) * b (X.δ 0 (X.δ 1 x))

def cupOne43 (a : C₂ X 4) (b : C₂ X 3) : C₂ X 6 :=
  fun x => a (X.δ 1 (X.δ 2 x)) * b (X.δ 4 (X.δ 5 (X.δ 6 x))) +
    a (X.δ 2 (X.δ 3 x)) * b (X.δ 0 (X.δ 5 (X.δ 6 x))) +
    a (X.δ 3 (X.δ 4 x)) * b (X.δ 0 (X.δ 1 (X.δ 6 x))) +
    a (X.δ 4 (X.δ 5 x)) * b (X.δ 0 (X.δ 1 (X.δ 2 x)))

def cupOne34 (a : C₂ X 3) (b : C₂ X 4) : C₂ X 6 :=
  fun x => a (X.δ 1 (X.δ 2 (X.δ 3 x))) * b (X.δ 5 (X.δ 6 x)) +
    a (X.δ 2 (X.δ 3 (X.δ 4 x))) * b (X.δ 0 (X.δ 6 x)) +
    a (X.δ 3 (X.δ 4 (X.δ 5 x))) * b (X.δ 0 (X.δ 1 x))

def cupOne23 (a : C₂ X 2) (b : C₂ X 3) : C₂ X 4 :=
  fun x => a (X.δ 1 (X.δ 2 x)) * b (X.δ 4 x) +
    a (X.δ 2 (X.δ 3 x)) * b (X.δ 0 x)

def cup33 (a : C₂ X 3) (b : C₂ X 3) : C₂ X 6 :=
  fun x => a (X.δ 4 (X.δ 5 (X.δ 6 x))) * b (X.δ 0 (X.δ 1 (X.δ 2 x)))

def cup23 (a : C₂ X 2) (b : C₂ X 3) : C₂ X 5 :=
  fun x => a (X.δ 3 (X.δ 4 (X.δ 5 x))) * b (X.δ 0 (X.δ 1 x))

def cup32 (a : C₂ X 3) (b : C₂ X 2) : C₂ X 5 :=
  fun x => a (X.δ 4 (X.δ 5 x)) * b (X.δ 0 (X.δ 1 (X.δ 2 x)))

def cup22 (a : C₂ X 2) (b : C₂ X 2) : C₂ X 4 :=
  fun x => a (X.δ 3 (X.δ 4 x)) * b (X.δ 0 (X.δ 1 x))

def cupOne24 (a : C₂ X 2) (b : C₂ X 4) : C₂ X 5 :=
  fun x => a (X.δ 1 (X.δ 2 (X.δ 3 x))) * b (X.δ 5 x) +
    a (X.δ 2 (X.δ 3 (X.δ 4 x))) * b (X.δ 0 x)

theorem formula33 (a : C₂ X 3) (b : C₂ X 3) :
    d (ZMod 2) X 5 (cupOne33 a b) =
      cupOne43 (d (ZMod 2) X 3 a) b + cupOne34 a (d (ZMod 2) X 3 b) +
      cup33 a b + cup33 b a := by
  funext x
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.add_apply,
    cupOne33, cupOne43, cupOne34, cup33, reorder]
  grind

theorem formula23 (a : C₂ X 2) (b : C₂ X 3) :
    d (ZMod 2) X 4 (cupOne23 a b) =
      cupOne33 (d (ZMod 2) X 2 a) b + cupOne24 a (d (ZMod 2) X 3 b) +
      cup23 a b + cup32 b a := by
  funext x
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.add_apply,
    cupOne23, cupOne33, cupOne24, cup23, cup32, reorder]
  grind

theorem formula22 (a b : C₂ X 2) :
    d (ZMod 2) X 4 (cup22 a b) =
      cup32 (d (ZMod 2) X 2 a) b + cup23 a (d (ZMod 2) X 2 b) := by
  funext x
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.add_apply, cup22, cup32, cup23, reorder]
  grind

/-- Cup-two provides the cross term needed for additivity. The faces are
[0,…,i,j,…,k] and [i,…,j,k,…,n] for i < j < k. -/
def cupTwo33 (a : C₂ X 3) (b : C₂ X 3) : C₂ X 4 :=
  fun x => a (X.δ 4 x) * b (X.δ 2 x) +
    a (X.δ 1 x) * b (X.δ 3 x) +
    a (X.δ 4 x) * b (X.δ 0 x) +
    a (X.δ 2 x) * b (X.δ 0 x)

def cupTwo43 (a : C₂ X 4) (b : C₂ X 3) : C₂ X 5 :=
  fun x => a (X.δ 5 x) * b (X.δ 2 (X.δ 3 x)) +
    a (X.δ 1 x) * b (X.δ 3 (X.δ 4 x)) +
    a (X.δ 5 x) * b (X.δ 0 (X.δ 3 x)) +
    a (X.δ 2 x) * b (X.δ 0 (X.δ 4 x)) +
    a (X.δ 5 x) * b (X.δ 0 (X.δ 1 x)) +
    a (X.δ 3 x) * b (X.δ 0 (X.δ 1 x))

def cupTwo34 (a : C₂ X 3) (b : C₂ X 4) : C₂ X 5 :=
  fun x => a (X.δ 4 (X.δ 5 x)) * b (X.δ 2 x) +
    a (X.δ 1 (X.δ 5 x)) * b (X.δ 3 x) +
    a (X.δ 1 (X.δ 2 x)) * b (X.δ 4 x) +
    a (X.δ 4 (X.δ 5 x)) * b (X.δ 0 x) +
    a (X.δ 2 (X.δ 5 x)) * b (X.δ 0 x) +
    a (X.δ 2 (X.δ 3 x)) * b (X.δ 0 x)

theorem formulaTwo (a : C₂ X 3) (b : C₂ X 3) :
    d (ZMod 2) X 4 (cupTwo33 a b) =
      cupTwo43 (d (ZMod 2) X 3 a) b + cupTwo34 a (d (ZMod 2) X 3 b) +
      cupOne33 a b + cupOne33 b a := by
  funext x
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.add_apply,
    cupTwo33, cupTwo43, cupTwo34, cupOne33, reorder]
  grind

def onCycles (a : Cycles (ZMod 2) X 3) : Cycles (ZMod 2) X 5 :=
  ⟨cupOne33 a.val a.val, by
    have e : d (ZMod 2) X 3 a.val = 0 := a.property
    change d (ZMod 2) X 5 _ = 0
    rw [formula33,e]
    funext x
    simp [cupOne43,cupOne34]
    grind⟩

def classOf (a : Cycles (ZMod 2) X 3) : Cohomology.H (ZMod 2) X 5 :=
  ofCycle (ZMod 2) X 5 (onCycles a)

/-- The square of a coboundary is the coboundary of h ∪₁ dh + h ∪ h. -/
theorem classOf_boundary (h : C₂ X 2) : classOf (coboundary (ZMod 2) X 2 h) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨cupOne23 h (d (ZMod 2) X 2 h) + cup22 h h, Subtype.ext ?_⟩
  change d (ZMod 2) X 4 _ = cupOne33 (d (ZMod 2) X 2 h) (d (ZMod 2) X 2 h)
  rw [map_add,formula23,d_d,formula22]
  funext x
  simp [cupOne24]
  grind

theorem classOf_add (a b : Cycles (ZMod 2) X 3) :
    classOf (a+b) = classOf a + classOf b := by
  unfold classOf
  rw [← map_add]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨cupTwo33 a.val b.val, Subtype.ext ?_⟩
  change d (ZMod 2) X 4 _ =
    cupOne33 (a.val+b.val) (a.val+b.val) - (cupOne33 a.val a.val + cupOne33 b.val b.val)
  rw [formulaTwo, show d (ZMod 2) X 3 a.val = 0 from a.property,
      show d (ZMod 2) X 3 b.val = 0 from b.property]
  funext x
  simp [cupTwo43,cupTwo34,cupOne33]
  grind

def fromCycles (X : SSet.{0}) : Cycles (ZMod 2) X 3 →+ Cohomology.H (ZMod 2) X 5 :=
  AddMonoidHom.mk' classOf classOf_add

/-- The Steenrod square Sq² in degree 3 on simplicial sets. -/
def sq2 (X : SSet.{0}) : Cohomology.H (ZMod 2) X 3 →+ Cohomology.H (ZMod 2) X 5 :=
  QuotientAddGroup.lift _ (fromCycles X) (by
    rintro _ ⟨h,rfl⟩
    exact classOf_boundary h)

theorem natural (f : X ⟶ Y) (a : Cohomology.H (ZMod 2) Y 3) :
    sq2 X (Cohomology.pull (ZMod 2) f 3 a) =
      Cohomology.pull (ZMod 2) f 5 (sq2 Y a) := by
  obtain ⟨c,rfl⟩ := exists_cycle a
  change ofCycle (ZMod 2) X 5 (onCycles (pullCycle (ZMod 2) f 3 c)) =
    ofCycle (ZMod 2) X 5 (pullCycle (ZMod 2) f 5 (onCycles c))
  congr 1
  apply Subtype.ext
  funext x
  simp [onCycles, pullCycle, pre, cupOne33, SSet.δ_naturality_apply]

end SU4.Square
