module

public import SU4.Classification
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Theorem A by adding one spherical generator to the two maps used for
ordinary degree. The multiplier 6 comes from the last-column fibration,
as in §4.2. The resulting construction uses no higher Postnikov stages.
-/
@[expose] public section
noncomputable section
namespace SU4

abbrev V := EuclideanSpace ℂ (Fin 4)
abbrev Sphere7 := ↥(Metric.sphere (0 : V) 1)

def lastVector : C(G,V) where
  toFun g := WithLp.toLp 2 (g.val.col 3)
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℂ)).comp
    exact continuous_pi fun j => (continuous_apply_apply j 3).comp continuous_subtypeVal

theorem lastVector_norm (g : G) : ‖lastVector g‖ = 1 := by
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have he := congrArg (fun A => A 3 3) (Matrix.mem_unitaryGroup_iff'.mp hu)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ite_true] at he
  have h : inner ℂ (lastVector g) (lastVector g) = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact he
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h]
  simp

/-- Projection with fiber SU(3). -/
def lastColumn : C(G,Sphere7) where
  toFun g := ⟨lastVector g, mem_sphere_zero_iff_norm.mpr (lastVector_norm g)⟩
  continuous_toFun := Continuous.subtype_mk lastVector.continuous _

/-- Geometric inputs for the third generator. The last field says that a
degree-six map of the sphere lifts through the last-column projection. -/
structure SphereData (u : Generators) where
  vanishes3 : Subsingleton (H Sphere7 3)
  vanishes5 : Subsingleton (H Sphere7 5)
  volume : H Sphere7 7
  projection : pull lastColumn 7 volume = u.x7
  lift : C(Sphere7,G)
  six : HasMultiplier (lastColumn.comp lift) 7 6

variable {u : Generators}

/-- The spherical contribution to the multidegree is (0,0,6). -/
theorem SphereData.multidegree (b : SphereData u) :
    HasMultidegree (b.lift.comp lastColumn) ⟨0,0,6⟩ := by
  refine ⟨⟨_,u.gen3,?_⟩,⟨_,u.gen5,?_⟩,⟨_,u.gen7,?_⟩⟩
  · rw [pull_comp, b.vanishes3.elim (pull b.lift 3 u.x3) 0, map_zero, zero_smul]
  · rw [pull_comp, b.vanishes5.elim (pull b.lift 5 u.x5) 0, map_zero, zero_smul]
  · rw [pull_comp, ← b.projection, ← pull_comp lastColumn b.lift, b.six.on_class, map_zsmul]

def realize (b : SphereData u) (i j k : ℤ) : Self :=
  diagonal i j * (b.lift.comp lastColumn)^k

theorem realize_multidegree (h : AxisTests) (s : ConjugationSigns u) (b : SphereData u)
    (i j k : ℤ) : HasMultidegree (realize b i j k) (Multi.combination i j k) := by
  have e := (diagonal_multidegree u h s i j).mul h (b.multidegree.zpow h k)
  simpa [realize, Multi.combination, mul_comm k] using e

def TheoremA : Prop :=
  ∀ t : Multi, (∃ f : Self, HasMultidegree f t) ↔ t.admissible

/-- Theorem A conditional on the cohomology, operation and sphere computations. -/
theorem theoremA (u : Generators) (h : AxisTests) (s : ConjugationSigns u)
    (ops : ParityOperations) (power : Operation 3 7) (b : SphereData u) : TheoremA := by
  intro t
  constructor
  · rintro ⟨f,hf⟩
    exact hf.admissible ops power
  · intro ht
    obtain ⟨i,j,k,rfl⟩ := (Multi.admissible_iff_combination t).mp ht
    exact ⟨_,realize_multidegree h s b i j k⟩

/-- The deduction stated immediately after Theorem A on page 388. -/
theorem corollaryB_of_theoremA (u : Generators) (h : TheoremA) : CorollaryB := by
  intro d
  rw [← Multi.exists_product_iff]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨t,ht⟩ := u.exists_multidegree f
    exact ⟨t,(h t).mp ⟨f,ht⟩,(ht.degree u).unique hf⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨f,hf⟩ := (h t).mpr ht
    exact ⟨f,hf.degree u⟩

end SU4
