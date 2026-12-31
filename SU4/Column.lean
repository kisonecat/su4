module

public import SU4.Sphere
public import SU4.Homotopy
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.GroupTheory.OrderOfElement

/-!
The lifting argument for the last-column projection (§4.2). We use mathlib's
sixth homotopy group, written multiplicatively, for the obstruction group.
The size calculation and exactness for the fibration are open inputs.
-/
@[expose] public section
noncomputable section
namespace SU4

abbrev FiberGroup := Matrix.specialUnitaryGroup (Fin 3) ℂ
abbrev Obstruction := HomotopyGroup.Pi 6 FiberGroup 1

/-- The required part of the exact homotopy sequence, using degree to
identify π₇(S⁷) with ℤ. A lift up to homotopy suffices. -/
structure ColumnSequence where
  boundary : Multiplicative ℤ →* Obstruction
  exactAtSphere : ∀ (f : C(Sphere7,Sphere7)) (k : ℤ),
    HasMultiplier f 7 k → boundary (Multiplicative.ofAdd k) = 1 →
    ∃ g : C(Sphere7,G), f.Homotopic (lastColumn.comp g)

theorem ColumnSequence.vanishes (seq : ColumnSequence) (order : Nat.card Obstruction = 6) :
    seq.boundary (Multiplicative.ofAdd 6) = 1 := by
  have e : Multiplicative.ofAdd (6 : ℤ) = (Multiplicative.ofAdd (1 : ℤ))^6 := by
    decide
  rw [e, map_pow]
  simpa only [order] using
    (pow_card_eq_one' (x := seq.boundary (Multiplicative.ofAdd 1)))

theorem ColumnSequence.lift_six (seq : ColumnSequence) (order : Nat.card Obstruction = 6)
    (spheres : ∀ k : ℤ, ∃ f : C(Sphere7,Sphere7), HasMultiplier f 7 k) :
    ∃ g : C(Sphere7,G), HasMultiplier (lastColumn.comp g) 7 6 := by
  obtain ⟨f,hf⟩ := spheres 6
  obtain ⟨g,hg⟩ := seq.exactAtSphere f 6 hf (seq.vanishes order)
  exact ⟨g,hf.homotopic hg⟩

theorem theoremA_of_column_sequence (u : Generators) (h : AxisTests) (s : ConjugationSigns u)
    (ops : ParityOperations) (power : Operation 3 7)
    (seq : ColumnSequence) (order : Nat.card Obstruction = 6)
    (spheres : ∀ k : ℤ, ∃ f : C(Sphere7,Sphere7), HasMultiplier f 7 k)
    (h3 : Subsingleton (H Sphere7 3)) (h5 : Subsingleton (H Sphere7 5))
    (v : H Sphere7 7) (hv : pull lastColumn 7 v = u.x7) : TheoremA := by
  obtain ⟨g,hg⟩ := seq.lift_six order spheres
  exact theoremA u h s ops power ⟨h3,h5,v,hv,g,hg⟩

end SU4
