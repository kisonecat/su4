module

public import SU4.Consequences
public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
public import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Conjugation on SU(4) and realization of ordinary degrees

The first column intertwines complex conjugation on SU(k) with conjugation
on the unit sphere in ℂᵏ. In degree 2k−1, the homology map of this projection
is injective. The sign is therefore the sign of the real determinant, (-1)^k.
The block inclusion preserves the lower classes. We carry the three signs
over to singular cohomology using the Kronecker pairing.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicTopology Metric Module TauCeti
open scoped Topology Topology.Homotopy

namespace SU4.Sign

abbrev U := ModuleCat.of ℤ ℤ
abbrev Hₙ (n : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj U
abbrev BallSphere (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1

open TauCeti.TopCat in
/-- Compare the fibration to the identity of the sphere. On the top cell the
relative homology map is the map on H₀ of fibres, hence an isomorphism.
The absolute group injects into the relative one by exactness. -/
theorem mono_base {n : ℕ} (hn : 1 ≤ n) {E : TopCat.{0}}
    (p : E ⟶ TopCat.of (BallSphere n)) (hp : serreFibrations p)
    (hc : ∀ b, PathConnectedSpace (p.fiber b))
    (hz : ∀ b, IsZero ((Hₙ n).obj (p.fiber b))) :
    Mono ((Hₙ n).map p) := by
  let h : Fintype.card (Fin (n+1)) = n+1 := Fintype.card_fin _
  let _ := sphereRelCWComplex h
  let B := TopCat.of (BallSphere n)
  let e := spherePreimageSkeletonPairIso h (p := p) hn
  let i := spherePreimageSkeletonPairIso h (p := 𝟙 B) hn
  let f := TopCat.Hom.preimagePairMap p (Category.comp_id p)
    (skeletonLT_subset_skeletonLT_succ (Set.univ : Set (BallSphere n)) n)
  have hf : IsIso (TopPair.singularHomologyMap f U n) := by
    have hh := isIso_singularHomologyMap_preimagePairMap (C := Set.univ)
      (p := p) (p' := 𝟙 B) (f := p) hp (serreFibrations.id_mem B) ℤ (Category.comp_id p) n n
    apply hh
    intro j q hq
    obtain rfl : q = 0 := by omega
    let b := Topology.RelCWComplex.map n j 0
    have : PathConnectedSpace (p.fiber b) := hc b
    have : PathConnectedSpace (TopCat.Hom.fiber (𝟙 B) b) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_singleton b)
    exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε U _)
  let P := TopPair.ofSubset (p ⁻¹' {spherePolePoint h})
  let Q := TopPair.ofSubset ((𝟙 B) ⁻¹' {spherePolePoint h})
  let φ : P ⟶ Q := e.inv ≫ f ≫ i.hom
  have hφ : TopPair.Hom.fst φ = p := by
    have he : TopPair.Hom.fst f ≫ TopPair.Hom.fst i.hom = TopPair.Hom.fst e.hom ≫ p := by
      ext x
      simp only [f, i, e, ConcreteCategory.comp_apply, TopCat.Hom.preimagePairMap_fst]
      exact (spherePreimageSkeletonPairIso_hom_fst_apply h (p := 𝟙 B) hn _).trans
        ((TopCat.Hom.coe_preimageMap_apply p (Category.comp_id p) _ _).trans
          (congrArg p (spherePreimageSkeletonPairIso_hom_fst_apply h (p := p) hn x).symm))
    rw [show φ = e.inv ≫ f ≫ i.hom from rfl, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
      he, ← Category.assoc, ← TopPair.Hom.fst_comp, e.inv_hom_id,
      TopPair.Hom.fst_id, Category.id_comp]
  have hφ' : IsIso (TopPair.singularHomologyMap φ U n) := by
    unfold φ
    rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp,
      ← TopPair.singularHomologyMapIso_inv, ← TopPair.singularHomologyMapIso_hom]
    infer_instance
  have hπ : Mono (P.singularHomologyπ U n) :=
    (P.singularHomology_exact_space U n).mono_g ((hz (spherePolePoint h)).eq_of_src _ _)
  have he := TopPair.singularHomologyπ_naturality φ U n
  rw [hφ] at he
  have hh : Mono (P.singularHomologyπ U n ≫ TopPair.singularHomologyMap φ U n) :=
    mono_comp _ _
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hh he

open Matrix

abbrev SU (n : ℕ) := specialUnitaryGroup (Fin n) ℂ
abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev S (n : ℕ) := sphere (0 : V n) 1

def col (n : ℕ) : TopCat.of (SU (1+n)) ⟶ TopCat.of (S (1+n)) :=
  TopCat.ofHom ⟨specialUnitarySphereMap n, continuous_specialUnitarySphereMap ℂ n⟩

def bar (n : ℕ) : TopCat.of (SU n) ⟶ TopCat.of (SU n) :=
  TopCat.ofHom (⟨fun g => ⟨(g⁻¹).val.transpose, by
    obtain ⟨hu,hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp (g⁻¹).property
    exact Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hu, (Matrix.det_transpose _).trans hd⟩⟩,
    by
      apply Continuous.subtype_mk
      exact (continuous_star.comp continuous_subtypeVal).matrix_transpose⟩ : C(SU n,SU n))

@[simp] theorem bar_entry {n : ℕ} (A : SU n) (i j : Fin n) :
    (bar n A).val i j = star (A.val i j) := rfl

def realConj (n : ℕ) : V n →ₗᵢ[ℝ] V n where
  toLinearMap :=
    let e := WithLp.linearEquiv 2 ℝ (Fin n → ℂ)
    e.symm.toLinearMap ∘ₗ
      (LinearMap.pi fun i : Fin n =>
        Complex.conjLIE.toLinearEquiv.toLinearMap ∘ₗ LinearMap.proj i) ∘ₗ e.toLinearMap
  norm_map' _ := PiLp.norm_eq_of_forall_norm_eq (fun _ => Complex.norm_conj _)

theorem det_realConj (n : ℕ) : LinearMap.det (realConj n).toLinearMap = (-1 : ℝ)^n := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℂ)
  let c : ℂ →ₗ[ℝ] ℂ := Complex.conjLIE.toLinearEquiv.toLinearMap
  have h := LinearMap.det_conj
    (LinearMap.pi fun i : Fin n => c ∘ₗ LinearMap.proj i) e.symm
  refine h.trans ?_
  rw [LinearMap.det_pi (fun _ : Fin n => c)]
  simp [c]

def sphereBar (n : ℕ) : TopCat.of (S n) ⟶ TopCat.of (S n) :=
  TopCat.ofHom ⟨(realConj n).unitSphereMap, (realConj n).continuous_unitSphereMap⟩

theorem bar_col (n : ℕ) : bar (1+n) ≫ col n = col n ≫ sphereBar (1+n) := by
  ext A : 1
  change specialUnitarySphereMap n (bar (1+n) A) =
    (realConj _).unitSphereMap (specialUnitarySphereMap n A)
  apply Subtype.ext
  rw [LinearIsometry.coe_unitSphereMap_apply]
  rw [coe_specialUnitarySphereMap, coe_specialUnitarySphereMap]
  rfl

theorem mono_col {n m : ℕ} [NeZero n] (hd : finrank ℝ (V (1+n)) = m+1)
    (hm : 1 ≤ m) (hz : IsZero ((Hₙ m).obj (TopCat.of (SU n)))) :
    Mono ((Hₙ m).map (col n)) := by
  let e : S (1+n) ≃ₜ BallSphere m :=
    sphereHomeomorphOfFinrankEq (hd.trans finrank_euclideanSpace_fin.symm)
  let p : TopCat.of (SU (1+n)) ⟶ TopCat.of (BallSphere m) := col n ≫ (TopCat.isoOfHomeo e).hom
  have hp : TauCeti.TopCat.serreFibrations p :=
    MorphismProperty.RespectsIso.postcomp TauCeti.TopCat.serreFibrations _ _
      (specialUnitarySphereMap_mem_serreFibrations (𝕜 := ℂ) (n := n))
  let t (b : BallSphere m) : SU n ≃ₜ p.fiber b :=
    let h := exists_trivialization_specialUnitarySphereMap (𝕜 := ℂ) (n := n) (e.symm b)
    (h.choose.preimageSingletonHomeomorph h.choose_spec).symm.trans (Homeomorph.setCongr (by
      ext A
      exact e.eq_symm_apply))
  have hp' := mono_base hm p hp (fun b => (t b).pathConnectedSpace)
    (fun b => hz.of_iso (((Hₙ m).mapIso (TopCat.isoOfHomeo (t b))).symm))
  unfold p at hp'
  rw [Functor.map_comp] at hp'
  exact mono_of_mono _ ((Hₙ m).map (TopCat.isoOfHomeo (Y := TopCat.of (BallSphere m)) e).hom)

def block (n : ℕ) : TopCat.of (SU n) ⟶ TopCat.of (SU (1+n)) :=
  (TopCat.isoOfHomeo (specialUnitarySphereFiberHomeomorph ℂ n)).hom ≫
    (col n).fiberι (col n 1)

theorem block_apply {n : ℕ} (A : SU n) :
    block n A = specialUnitaryGroup.fromBlocksOne ℂ 1 n A := by
  unfold block
  rw [ConcreteCategory.comp_apply, TopCat.Hom.fiberι_apply]
  exact coe_specialUnitarySphereFiberHomeomorph_apply A

theorem block_bar (n : ℕ) : block n ≫ bar (1+n) = bar n ≫ block n := by
  ext A : 1
  change bar (1+n) (block n A) = block n (bar n A)
  rw [block_apply, block_apply]
  apply Subtype.ext
  ext i j
  erw [bar_entry]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [apply_ite star]
  rfl

abbrev HR (R : Type) [CommRing R] (m : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} R) m).obj (ModuleCat.of R R)

theorem blockIsoOver (R : Type) [CommRing R] {m n : ℕ} [NeZero n]
    (hm : m < 2*n) :
    IsIso ((HR R m).map (block n)) := by
  have hdim : finrank ℝ (V (1+n)) = 2*n+1+1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  have hi : IsIso ((HR R m).map ((col n).fiberι (col n 1))) :=
    TauCeti.TopCat.isIso_singularHomologyMap_fiberι R
      (specialUnitarySphereMap_mem_serreFibrations (𝕜 := ℂ) (n := n))
      (b := col n 1) (n := 2*n) (fun j hj =>
        subsingleton_homotopyGroup_sphere_of_lt (n := 2*n+1) hdim (by simpa using hj) _) hm
  unfold block
  rw [Functor.map_comp]
  infer_instance

theorem blockIso {m n : ℕ} [NeZero n] (hm : m < 2*n) :
    IsIso ((Hₙ m).map (block n)) := blockIsoOver ℤ hm

theorem base_sign {n m : ℕ} [NeZero n] (hm : m = 2*n)
    (hz : IsZero ((Hₙ (m+1)).obj (TopCat.of (SU n)))) :
    (Hₙ (m+1)).map (bar (1+n)) =
      (SignType.sign ((-1 : ℝ)^(1+n)) : ℤ) • 𝟙 _ := by
  have hd : finrank ℝ (V (1+n)) = m+2 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    omega
  have := mono_col (m := m+1) hd (by omega) hz
  have he : (Hₙ (m+1)).map (sphereBar (1+n)) =
      (SignType.sign ((-1 : ℝ)^(1+n)) : ℤ) • 𝟙 _ := by
    rw [← det_realConj]
    exact singularHomologyFunctor_map_unitSphereMap U hd _
  rw [← cancel_mono ((Hₙ (m+1)).map (col n)), ← Functor.map_comp, bar_col,
    Functor.map_comp, he, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

theorem lift_sign {n m : ℕ} [NeZero n] (hm : m < 2*n) {k : ℤ}
    (hs : (Hₙ m).map (bar n) = k • 𝟙 _) :
    (Hₙ m).map (bar (1+n)) = k • 𝟙 _ := by
  have := blockIso hm
  rw [← cancel_epi ((Hₙ m).map (block n)), ← Functor.map_comp, block_bar,
    Functor.map_comp, hs, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

theorem one_trivial : Subsingleton (SU 1) := by
  have h (A : SU 1) : A.val 0 0 = 1 :=
    (det_fin_one _).symm.trans A.property.2
  constructor
  intro A B
  apply Subtype.ext
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h, h]

theorem three : (Hₙ 3).map (bar 4) = (1 : ℤ) • 𝟙 _ := by
  have := one_trivial
  have hs : IsZero ((Hₙ 3).obj (TopCat.of (SU 1))) :=
    isZero_singularHomologyFunctor_of_contractibleSpace U (TopCat.of (SU 1)) (by decide)
  have he := base_sign (n := 1) (m := 2) rfl hs
  norm_num at he
  apply lift_sign (n := 3) (by decide)
  apply lift_sign (n := 2) (by decide)
  simpa using he

theorem five : (Hₙ 5).map (bar 4) = (-1 : ℤ) • 𝟙 _ := by
  have he := base_sign (n := 2) (m := 4) rfl
    (isZero_singularHomology_specialUnitaryGroup_two U (by decide) (by decide))
  apply lift_sign (n := 3) (by decide)
  norm_num at he
  simpa using he

theorem seven : (Hₙ 7).map (bar 4) = (1 : ℤ) • 𝟙 _ := by
  have he := base_sign (n := 3) (m := 6) rfl
    (isZero_singularHomology_specialUnitaryGroup_three ℤ
      (by decide) (by decide) (by decide) (by decide))
  norm_num at he
  simpa using he

attribute [local instance 1100] ModuleCat.instLinear

theorem pull_sign {n : ℕ} {k : ℤ} (hs : (Hₙ n).map (bar 4) = k • 𝟙 _) (x : H G n) :
    pull conjugate n x = k • x := by
  apply (Compare.equiv ℤ G n).injective
  unfold pull
  rw [Compare.natural, map_zsmul]
  apply ((TopCat.of G).singularKronecker_bijective_of_projective_homology_lt
    (R := U) U n (fun j _ => Bundle.projective ℤ j)).injective
  have he : (Hₙ n).map (TopCat.ofHom conjugate) = k • 𝟙 _ := hs
  rw [TopCat.singularKronecker_naturality, map_zsmul]
  erw [he, Preadditive.zsmul_comp, Category.id_comp]

end SU4.Sign

namespace SU4

theorem conjugationSigns (u : Generators) : ConjugationSigns u where
  three := by simpa using Sign.pull_sign Sign.three u.x3
  five := by simpa using Sign.pull_sign Sign.five u.x5
  seven := by simpa using Sign.pull_sign Sign.seven u.x7

theorem witness_hasDegree {d : ℤ} (hd : Odd d ∨ 8 ∣ d) : HasDegree (witness d) d :=
  witness_degree generators axisTests (conjugationSigns _) hd

/-- The realization direction of Corollary B for all integers. -/
theorem realization {d : ℤ} (hd : Odd d ∨ 8 ∣ d) : d ∈ degrees :=
  ⟨_, witness_hasDegree hd⟩

theorem corollaryB_of_operations (ops : ParityOperations) : CorollaryB :=
  corollaryB_of_signs_and_operations (conjugationSigns _) ops

end SU4
