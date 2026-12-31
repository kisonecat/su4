module

public import SU4.Compare
public import SU4.Bundle

/-! The additive calculation in the cohomology used by `HasDegree`. -/
@[expose] public section
noncomputable section
namespace SU4

variable {n : ℕ}

/-- All eight supported cohomology groups are infinite cyclic. -/
def integralEquiv (hn : Bundle.supported n) : H G n ≃+ ℤ :=
  (Compare.equiv ℤ G n).trans (Bundle.cohomologyEquiv ℤ hn).toAddEquiv

theorem integralGenerator (hn : Bundle.supported n) : ∃ x : H G n, Generates x := by
  let e := (integralEquiv hn).symm
  refine ⟨e 1, ?_⟩
  have h : (fun k : ℤ => k • e 1) = e := by
    funext k
    rw [← map_zsmul]
    simp
  unfold Generates
  rw [h]
  exact e.bijective

theorem cohomology_zero (hn : ¬ Bundle.supported n) (x : H G n) : x = 0 := by
  have h := (TopCat.of G).isZero_singularCohomology_of_projective_homology_lt
    (R := ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (n := n)
    (fun j _ => Bundle.projective ℤ j) (Bundle.vanishes ℤ hn)
  exact (Compare.equiv ℤ G n).injective
    ((ModuleCat.isZero_iff_subsingleton.mp h).elim _ _)

/-- Every continuous self-map has a well-defined degree. -/
theorem existsUnique_degree (f : Self) : ∃! d, HasDegree f d := by
  obtain ⟨_,hx⟩ := integralGenerator (n := 15) (by unfold Bundle.supported; decide)
  obtain ⟨d,hd⟩ := hx.exists_multiplier f
  exact ⟨d,hd,fun _ he => he.unique hd⟩

theorem existsUnique_multidegree (f : Self) : ∃! t, HasMultidegree f t := by
  obtain ⟨_,hx⟩ := integralGenerator (n := 3) (by unfold Bundle.supported; decide)
  obtain ⟨_,hy⟩ := integralGenerator (n := 5) (by unfold Bundle.supported; decide)
  obtain ⟨_,hz⟩ := integralGenerator (n := 7) (by unfold Bundle.supported; decide)
  obtain ⟨a,ha⟩ := hx.exists_multiplier f
  obtain ⟨b,hb⟩ := hy.exists_multiplier f
  obtain ⟨c,hc⟩ := hz.exists_multiplier f
  refine ⟨⟨a,b,c⟩, ⟨ha,hb,hc⟩, ?_⟩
  rintro ⟨u,v,w⟩ ⟨hu,hv,hw⟩
  have e : u = a := hu.unique ha
  have f' : v = b := hv.unique hb
  have g : w = c := hw.unique hc
  rw [e,f',g]

theorem zero_mem : 0 ∈ degrees := by
  obtain ⟨x,hx⟩ := integralGenerator (n := 15) (by unfold Bundle.supported; decide)
  exact ⟨ContinuousMap.const G (1 : G), x, hx, by rw [pull_const_odd (by decide), zero_smul]⟩

theorem one_mem : 1 ∈ degrees := by
  obtain ⟨_,hx⟩ := integralGenerator (n := 15) (by unfold Bundle.supported; decide)
  exact ⟨_,hx.identity⟩

end SU4
