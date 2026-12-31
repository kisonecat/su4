module

public import SU4.Square

/-!
The square of the product of an integral one-class and a two-class.
The cochain homotopy below implements the relevant case of the Cartan formula.
-/
@[expose] public section
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace SU4.Square
open Cohomology

variable {X : SSet.{0}}

def ab (a : C₂ X 1) (b : C₂ X 2) : C₂ X 3 :=
  fun x => a (X.δ 2 (X.δ 3 x)) * b (X.δ 0 x)

def abb (a : C₂ X 1) (b : C₂ X 2) : C₂ X 5 :=
  fun x => a (X.δ 2 (X.δ 3 (X.δ 4 (X.δ 5 x)))) *
    b (X.δ 0 (X.δ 4 (X.δ 5 x))) * b (X.δ 0 (X.δ 1 (X.δ 2 x)))

def aa (a : C₂ X 1) : C₂ X 2 :=
  fun x => a (X.δ 2 x) * a (X.δ 0 x)

/-- When dc = a ∪ a this cochain corrects the difference of the two sides. -/
def correction (a c : C₂ X 1) (b : C₂ X 2) : C₂ X 4 :=
  fun x =>
    a (X.δ 2 (X.δ 3 (X.δ 4 x))) * a (X.δ 0 (X.δ 3 (X.δ 4 x))) *
      b (X.δ 0 (X.δ 3 x)) * b (X.δ 0 (X.δ 1 x)) +
    c (X.δ 2 (X.δ 3 (X.δ 4 x))) *
      (b (X.δ 0 (X.δ 2 x)) * b (X.δ 0 (X.δ 4 x)) + b (X.δ 0 (X.δ 3 x)) * b (X.δ 0 (X.δ 1 x)))

set_option maxHeartbeats 3000000 in
theorem cartan_cochain (a c : C₂ X 1) (b : C₂ X 2)
    (ha : d (ZMod 2) X 1 a = 0) (hc : d (ZMod 2) X 1 c = aa a)
    (hb : d (ZMod 2) X 2 b = 0) :
    d (ZMod 2) X 4 (correction a c b) = cupOne33 (ab a b) (ab a b) - abb a b := by
  funext x
  -- Restrict the cocycle equations to faces of the test 5-simplex.
  have a012 := congrFun ha (X.δ 3 (X.δ 4 (X.δ 5 x)))
  have a013 := congrFun ha (X.δ 2 (X.δ 4 (X.δ 5 x)))
  have a123 := congrFun ha (X.δ 0 (X.δ 4 (X.δ 5 x)))
  have a023 := congrFun ha (X.δ 1 (X.δ 4 (X.δ 5 x)))
  have c012 := congrFun hc (X.δ 3 (X.δ 4 (X.δ 5 x)))
  have b1234 := congrFun hb (X.δ 0 (X.δ 5 x))
  have b1235 := congrFun hb (X.δ 0 (X.δ 4 x))
  have b1245 := congrFun hb (X.δ 0 (X.δ 3 x))
  have b1345 := congrFun hb (X.δ 0 (X.δ 2 x))
  have b2345 := congrFun hb (X.δ 0 (X.δ 1 x))
  have sq : ∀ t : ZMod 2, t*t = t := by decide
  have a01 := sq (a (X.δ 2 (X.δ 3 (X.δ 4 (X.δ 5 x)))))
  have a12 := sq (a (X.δ 0 (X.δ 3 (X.δ 4 (X.δ 5 x)))))
  simp (disch := decide) only [d_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul, Pi.sub_apply, Pi.zero_apply,
    correction, cupOne33, ab, abb, aa, reorder] at a012 a013 a123 a023 c012 b1234 b1235 b1245 b1345 b2345 ⊢
  grind

def chooseTwo (k : ℤ) := k * (k-1) / 2

private theorem twice (k : ℤ) : 2 * chooseTwo k = k * (k-1) := by
  have he : 2 ∣ k * (k-1) := by
    by_cases h : 2 ∣ k
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega) _
  exact Int.mul_ediv_cancel' he

theorem chooseTwo_add (m k : ℤ) :
    chooseTwo (m+k) = chooseTwo m + chooseTwo k + m*k := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  simp only [mul_add,twice]
  ring

/-- The binomial cochain witnesses that the reduced one-class has square zero. -/
private theorem primitive (a : Cycles ℤ X 1) :
    ∃ c : C₂ X 1, d (ZMod 2) X 1 c = aa (modCochain 2 X 1 a.val) := by
  refine ⟨fun x => (chooseTwo (a.val x) : ZMod 2), ?_⟩
  funext x
  have he := congrFun (show d ℤ X 1 a.val = 0 from a.property) x
  simp [d_apply,Fin.sum_univ_succ] at he
  have e : a.val (X.δ 1 x) = a.val (X.δ 2 x) + a.val (X.δ 0 x) := by omega
  simp [d_apply, Fin.sum_univ_succ, aa, modCochain, e, chooseTwo_add]
  grind

private theorem front (x : X _⦋3⦌) : cut 0 1 x (by decide) = X.δ 2 (X.δ 3 x) := by
  have e : interval 0 1 (n := 3) (by decide) =
      SimplexCategory.δ 2 ≫ SimplexCategory.δ 3 := by decide
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, e]

private theorem back (x : X _⦋3⦌) : cut 1 2 x (by decide) = X.δ 0 x := by
  have e : interval 1 2 (n := 3) (by decide) = SimplexCategory.δ 0 := by decide
  unfold cut SimplicialObject.δ
  rw [e]

private theorem front5 (x : X _⦋5⦌) : cut 0 3 x (by decide) = X.δ 4 (X.δ 5 x) := by
  have e : interval 0 3 (n := 5) (by decide) =
      SimplexCategory.δ 4 ≫ SimplexCategory.δ 5 := by decide
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, e]

private theorem back5 (x : X _⦋5⦌) : cut 3 2 x (by decide) = X.δ 0 (X.δ 1 (X.δ 2 x)) := by
  have e : interval 3 2 (n := 5) (by decide) =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by decide
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, e]

private theorem mod_ab (a : Cycles ℤ X 1) (b : Cycles ℤ X 2) :
    (modCycle 2 X 3 (cupCycle a b)).val =
      ab (modCochain 2 X 1 a.val) (modCochain 2 X 2 b.val) := by
  funext x
  simp [modCycle, modCochain, cupCycle, cupAt, front, back, ab]

private theorem mod_abb (a : Cycles ℤ X 1) (b : Cycles ℤ X 2) :
    (modCycle 2 X 5 (cupCycle (cupCycle a b) b)).val =
      abb (modCochain 2 X 1 a.val) (modCochain 2 X 2 b.val) := by
  funext x
  simp [modCycle, modCochain, cupCycle, cupAt, front5, back5, front, back, abb]

/-- Sq²(ρ(a ∪ b)) = ρ(a ∪ b ∪ b) when a and b are integral of degrees one and two. -/
theorem cartan (a : Cohomology.H ℤ X 1) (b : Cohomology.H ℤ X 2) :
    sq2 X (reduce 2 X 3 (cup (p := 1) (q := 2) a b)) = reduce 2 X 5 (cup (p := 3) (q := 2) (cup (p := 1) (q := 2) a b) b) := by
  obtain ⟨u,rfl⟩ := exists_cycle a
  obtain ⟨v,rfl⟩ := exists_cycle b
  change ofCycle (ZMod 2) X 5 (onCycles (modCycle 2 X 3 (cupCycle u v))) =
    ofCycle (ZMod 2) X 5 (modCycle 2 X 5 (cupCycle (cupCycle u v) v))
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  obtain ⟨c,hc⟩ := primitive u
  refine ⟨correction (modCochain 2 X 1 u.val) c (modCochain 2 X 2 v.val),Subtype.ext ?_⟩
  change d (ZMod 2) X 4 _ = cupOne33 (modCycle 2 X 3 (cupCycle u v)).val
    (modCycle 2 X 3 (cupCycle u v)).val - (modCycle 2 X 5 (cupCycle (cupCycle u v) v)).val
  rw [mod_ab,mod_abb]
  exact cartan_cochain _ _ _ (modCycle 2 X 1 u).property hc (modCycle 2 X 2 v).property

end SU4.Square
