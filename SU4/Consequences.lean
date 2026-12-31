module

public import SU4.Products
public import SU4.Classification

/-! Consequences of the integral calculation. -/
@[expose] public section
noncomputable section
namespace SU4

/-- The degree of every self-map is the product of its three multipliers. -/
theorem degree_product {f : Self} {t : Multi} (ht : HasMultidegree f t) :
    HasDegree f t.product :=
  ht.degree generators

theorem power_degree (k : ℤ) : HasDegree ((ContinuousMap.id G)^k) (k^3) := by
  have h := degree_product (generators.identity.zpow axisTests k)
  simpa [Multi.product, pow_succ, mul_assoc] using h

theorem cube_mem (k : ℤ) : k^3 ∈ degrees :=
  ⟨_, power_degree k⟩

theorem realize_degree (s : ConjugationSigns generators) {d : ℤ} (hd : Odd d ∨ 8 ∣ d) :
    d ∈ degrees :=
  ⟨_, witness_degree generators axisTests s hd⟩

theorem necessary (ops : ParityOperations) {d : ℤ} (h : d ∈ degrees) :
    Odd d ∨ 8 ∣ d := by
  obtain ⟨_,hf⟩ := h
  exact hf.allowed generators ops

theorem corollaryB_of_signs_and_operations (s : ConjugationSigns generators)
    (ops : ParityOperations) : CorollaryB :=
  corollaryB generators axisTests s ops

end SU4
