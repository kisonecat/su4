module

public import SU4.Square4
public import SU4.Cartan

/-!
# Cartan formula on products of integral degree-two classes

The first term of the correction evaluates a on 012 and 023 and b on
235 and 345 of a 5-simplex. The second uses a primitive of a ∪₁ a.
It exists for an integral lift by applying the binomial coefficient
identity to the cocycle equation on a tetrahedron.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace SU4.Square4
open Cohomology
open Square (C₂ cup22 reorder)

variable {X : SSet.{0}}

def abc (a b c : C₂ X 2) : C₂ X 6 :=
  fun x => a (X.δ 3 (X.δ 4 (X.δ 5 (X.δ 6 x)))) *
    b (X.δ 0 (X.δ 1 (X.δ 5 (X.δ 6 x)))) * c (X.δ 0 (X.δ 1 (X.δ 2 (X.δ 3 x))))

def one (a : C₂ X 2) : C₂ X 3 :=
  fun x => a (X.δ 1 x) * a (X.δ 3 x) + a (X.δ 2 x) * a (X.δ 0 x)

def correction (a c b : C₂ X 2) : C₂ X 5 :=
  fun x =>
    a (X.δ 3 (X.δ 4 (X.δ 5 x))) * a (X.δ 1 (X.δ 4 (X.δ 5 x))) *
      b (X.δ 0 (X.δ 1 (X.δ 4 x))) * b (X.δ 0 (X.δ 1 (X.δ 2 x))) +
    c (X.δ 3 (X.δ 4 (X.δ 5 x))) * one b (X.δ 0 (X.δ 1 x))

set_option maxHeartbeats 3000000 in
theorem cartan_cochain (a c b : C₂ X 2)
    (ha : d (ZMod 2) X 2 a = 0) (hc : d (ZMod 2) X 2 c = one a)
    (hb : d (ZMod 2) X 2 b = 0) :
    d (ZMod 2) X 5 (correction a c b) =
      cupTwo44 (cup22 a b) (cup22 a b) - (abc a a b + abc a b b) := by
  funext x
  have a1234 := congrFun ha (X.δ 0 (X.δ 5 (X.δ 6 x)))
  have a0234 := congrFun ha (X.δ 1 (X.δ 5 (X.δ 6 x)))
  have a0134 := congrFun ha (X.δ 2 (X.δ 5 (X.δ 6 x)))
  have a0124 := congrFun ha (X.δ 3 (X.δ 5 (X.δ 6 x)))
  have a0123 := congrFun ha (X.δ 4 (X.δ 5 (X.δ 6 x)))
  have b3456 := congrFun hb (X.δ 0 (X.δ 1 (X.δ 2 x)))
  have b2456 := congrFun hb (X.δ 0 (X.δ 1 (X.δ 3 x)))
  have b2356 := congrFun hb (X.δ 0 (X.δ 1 (X.δ 4 x)))
  have b2346 := congrFun hb (X.δ 0 (X.δ 1 (X.δ 5 x)))
  have b2345 := congrFun hb (X.δ 0 (X.δ 1 (X.δ 6 x)))
  have c0123 := congrFun hc (X.δ 4 (X.δ 5 (X.δ 6 x)))
  have sq : ∀ t : ZMod 2, t*t = t := by decide
  have a012 := sq (a (X.δ 3 (X.δ 4 (X.δ 5 (X.δ 6 x)))))
  have b456 := sq (b (X.δ 0 (X.δ 1 (X.δ 2 (X.δ 3 x)))))
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
    correction, cupTwo44, cup22, abc, one, reorder] at a1234 a0234 a0134 a0124 a0123 b3456 b2456 b2356 b2346 b2345 c0123 ⊢
  grind

theorem primitive (a : Cycles ℤ X 2) :
    ∃ c : C₂ X 2, d (ZMod 2) X 2 c = one (modCochain 2 X 2 a.val) := by
  refine ⟨fun x => (Square.chooseTwo (a.val x) : ZMod 2), ?_⟩
  funext x
  have he := congrFun (show d ℤ X 2 a.val = 0 from a.property) x
  simp [d_apply,Fin.sum_univ_succ] at he
  have e : a.val (X.δ 0 x) + a.val (X.δ 2 x) =
      a.val (X.δ 1 x) + a.val (X.δ 3 x) := by omega
  have h := congrArg (fun k => (Square.chooseTwo k : ZMod 2)) e
  simp [Square.chooseTwo_add] at h
  simp [d_apply,Fin.sum_univ_succ, one, modCochain]
  grind

private theorem front (x : X _⦋4⦌) : cut 0 2 x (by decide) = (X.δ 3 (X.δ 4 x)) := by
  have e : interval 0 2 (n := 4) (by decide) =
      SimplexCategory.δ 3 ≫ SimplexCategory.δ 4 := by decide
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, e]

private theorem back (x : X _⦋4⦌) : cut 2 2 x (by decide) = (X.δ 0 (X.δ 1 x)) := by
  have e : interval 2 2 (n := 4) (by decide) =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 := by decide
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, e]

private theorem front6 (x : X _⦋6⦌) : cut 0 4 x (by decide) = (X.δ 5 (X.δ 6 x)) := by
  have e : interval 0 4 (n := 6) (by decide) =
      SimplexCategory.δ 5 ≫ SimplexCategory.δ 6 := by decide
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, e]

private theorem back6 (x : X _⦋6⦌) : cut 4 2 x (by decide) = (X.δ 0 (X.δ 1 (X.δ 2 (X.δ 3 x)))) := by
  have e : interval 4 2 (n := 6) (by decide) =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 ≫ SimplexCategory.δ 3 := by decide
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, e]

private theorem mod_ab (a b : Cycles ℤ X 2) :
    (modCycle 2 X 4 (cupCycle a b)).val =
      cup22 (modCochain 2 X 2 a.val) (modCochain 2 X 2 b.val) := by
  funext x
  simp [modCycle,modCochain,cupCycle,cupAt,front,back,cup22]

private theorem mod_abc (a b c : Cycles ℤ X 2) :
    (modCycle 2 X 6 (cupCycle (cupCycle a b) c)).val =
      abc (modCochain 2 X 2 a.val) (modCochain 2 X 2 b.val) (modCochain 2 X 2 c.val) := by
  funext x
  simp [modCycle,modCochain,cupCycle,cupAt,front6,back6,front,back,abc]

/-- The Cartan formula for the reductions of two integral degree-two classes. -/
theorem cartan (a b : Cohomology.H ℤ X 2) :
    sq2 X (reduce 2 X 4 (cup (p := 2) (q := 2) a b)) =
      reduce 2 X 6 (cup (p := 4) (q := 2) (cup (p := 2) (q := 2) a a) b) +
      reduce 2 X 6 (cup (p := 4) (q := 2) (cup (p := 2) (q := 2) a b) b) := by
  obtain ⟨u,rfl⟩ := exists_cycle a
  obtain ⟨v,rfl⟩ := exists_cycle b
  change ofCycle (ZMod 2) X 6 (onCycles (modCycle 2 X 4 (cupCycle u v))) =
    ofCycle (ZMod 2) X 6 (modCycle 2 X 6 (cupCycle (cupCycle u u) v)) +
    ofCycle (ZMod 2) X 6 (modCycle 2 X 6 (cupCycle (cupCycle u v) v))
  rw [← map_add]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  obtain ⟨c,hc⟩ := primitive u
  refine ⟨correction (modCochain 2 X 2 u.val) c (modCochain 2 X 2 v.val),Subtype.ext ?_⟩
  change d (ZMod 2) X 5 _ = cupTwo44 (modCycle 2 X 4 (cupCycle u v)).val
    (modCycle 2 X 4 (cupCycle u v)).val -
      ((modCycle 2 X 6 (cupCycle (cupCycle u u) v)).val +
        (modCycle 2 X 6 (cupCycle (cupCycle u v) v)).val)
  rw [mod_ab,mod_abc,mod_abc]
  exact cartan_cochain _ _ _ (modCycle 2 X 2 u).property hc (modCycle 2 X 2 v).property

end SU4.Square4
