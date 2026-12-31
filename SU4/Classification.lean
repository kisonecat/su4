module

public import SU4.Necessity
public import SU4.Primitive

/-!
Ordinary degrees. The two-parameter family below suffices for Corollary B
without the mod-3 obstruction or any map out of the 7-sphere.
-/
@[expose] public section
noncomputable section
namespace SU4

/-- Entrywise complex conjugation, written as transpose after inversion. -/
def conjugate : Self where
  toFun g := ⟨(g⁻¹).val.transpose, by
    obtain ⟨hu,hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp (g⁻¹).property
    exact Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hu, (Matrix.det_transpose _).trans hd⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtypeVal.comp continuous_inv).matrix_transpose

@[simp] theorem conjugate_entry (g : G) (i j : Fin 4) :
    (conjugate g).val i j = star (g.val i j) := rfl

@[simp] theorem conjugate_conjugate (g : G) : conjugate (conjugate g) = g := by
  apply Subtype.ext
  ext i j
  simp

/-- The signs expected from conjugating Chern classes c₂, c₃, c₄. -/
structure ConjugationSigns (u : Generators) : Prop where
  three : pull conjugate 3 u.x3 = u.x3
  five : pull conjugate 5 u.x5 = -u.x5
  seven : pull conjugate 7 u.x7 = u.x7

theorem ConjugationSigns.multidegree {u : Generators} (s : ConjugationSigns u) :
    HasMultidegree conjugate ⟨1,-1,1⟩ :=
  ⟨⟨_,u.gen3,by simp [s.three]⟩, ⟨_,u.gen5,by simp [s.five]⟩, ⟨_,u.gen7,by simp [s.seven]⟩⟩

def diagonal (i j : ℤ) : Self := (ContinuousMap.id G)^i * conjugate^j

theorem diagonal_apply (i j : ℤ) (g : G) :
    diagonal i j g = g^i * (conjugate g)^j := rfl

theorem diagonal_multidegree (u : Generators) (h : AxisTests) (s : ConjugationSigns u)
    (i j : ℤ) : HasMultidegree (diagonal i j) (Multi.combination i j 0) := by
  have e := (u.identity.zpow h i).mul h (s.multidegree.zpow h j)
  simpa [diagonal, Multi.combination, sub_eq_add_neg] using e

/-- A concrete continuous self-map for every input d. The degree is d when
d satisfies the criterion in Corollary B. -/
def witness (d : ℤ) : Self :=
  diagonal (Multi.exponents d).1 (Multi.exponents d).2

theorem witness_degree (u : Generators) (h : AxisTests) (s : ConjugationSigns u)
    {d : ℤ} (hd : Odd d ∨ 8 ∣ d) : HasDegree (witness d) d := by
  have e := (diagonal_multidegree u h s (Multi.exponents d).1 (Multi.exponents d).2).degree u
  rw [Multi.exponents_product hd] at e
  exact e

/-- The exact closed statement of Corollary B, with no reference to a choice
of generators, operations or the family of witnesses. -/
def CorollaryB : Prop := ∀ d : ℤ, d ∈ degrees ↔ Odd d ∨ 8 ∣ d

/-- Corollary B conditional on the indicated topological calculations. -/
theorem corollaryB (u : Generators) (h : AxisTests) (s : ConjugationSigns u)
    (ops : ParityOperations) : CorollaryB := by
  intro d
  constructor
  · rintro ⟨f,hf⟩
    exact hf.allowed u ops
  · exact fun hd => ⟨witness d, witness_degree u h s hd⟩

theorem degrees_eq (u : Generators) (h : AxisTests) (s : ConjugationSigns u)
    (ops : ParityOperations) : degrees = {d : ℤ | Odd d ∨ 8 ∣ d} :=
  Set.ext (corollaryB u h s ops)

end SU4
