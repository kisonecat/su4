module

public import SU4.Rotation
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.ModTwoDegree

/-!
# Mod-two detection by the projective-space family

The first-column composite has a singleton fibre in an open set of
injectivity. Invariance of domain and the mod-two fundamental class
therefore give a nonzero homology map. Padding a line with a leading
zero restricts the rotation to a smaller special unitary block.
Using these inclusions, the same family in SU(4) detects all three
low-dimensional cohomology classes.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology Metric Module TauCeti
namespace SU4.Rotation

variable {n : ℕ}

abbrev K := ZMod 2
abbrev H₂ (m : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)
abbrev R (m : ℕ) := EuclideanSpace ℝ (Fin m)

theorem ColumnFormula.nonzero {f : C(Circle × CP n,Sign.S (n+1))} (hf : ColumnFormula f) :
    (H₂ (2*n+1)).map (TopCat.ofHom f) ≠ 0 := by
  let E := R 1 × (Fin n → ℂ)
  let F := R (2*n+1)
  let : ChartedSpace E (Circle × CP n) := prodChartedSpace (R 1) Circle (Fin n → ℂ) (CP n)
  let : Fact (finrank ℝ (Sign.V (n+1)) = 2*n+1+1) :=
    ⟨by rw [finrank_real_of_complex,finrank_euclideanSpace_fin]; omega⟩
  have hE : finrank ℝ E = 2*n+1 := by
    unfold E R
    rw [finrank_prod,finrank_euclideanSpace_fin,finrank_real_of_complex,finrank_fin_fun]
    omega
  have hF : finrank ℝ F = 2*n+1 := finrank_euclideanSpace_fin
  let x := ((-1 : Circle),ComplexProjectiveSpace.mk n (pole n))
  let U := f ⁻¹' {pole n}ᶜ
  have ho : IsOpen U := isClosed_singleton.isOpen_compl.preimage f.continuous
  have hx : x ∈ U := hf.moves
  have hpre : f ⁻¹' {f x} = {x} := by
    ext a
    change f a = f x ↔ a = x
    exact ⟨fun h => hf.inj (by rw [Set.mem_preimage,h]; exact hf.moves) hx h,
      fun h => congrArg f h⟩
  have hl : IsLocalHomeomorphOn f (f ⁻¹' {f x}) := by
    rw [hpre]
    apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
    rintro _ rfl
    exact ⟨U,ho.mem_nhds hx,ho.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
      f.continuous.continuousOn hf.inj (hE.trans hF.symm)⟩
  obtain ⟨μ,hμ,-⟩ := existsUnique_isFundamentalClass_of_subsingleton_units K
    (M := Circle × CP n) hE
  obtain ⟨ν,hν,-⟩ := existsUnique_isFundamentalClass_of_subsingleton_units K
    (M := Sign.S (n+1)) hF
  have hh := singularHomologyMap_eq_zero_iff_even_ncard hE hF
    (f := f) (y := f x) (by rw [hpre]; exact Set.finite_singleton _) hl hμ hν
  intro h
  have he := hh.mp (by rw [show (H₂ (2*n+1)).map (TopCat.ofHom f) = 0 from h]; rfl)
  simp [hpre] at he

theorem j1_nonzero : (H₂ 3).map (TopCat.ofHom (j 1)) ≠ 0 := by
  have hf : ColumnFormula ((Sign.col 1).hom.comp (j 1)) := by
    intro z v
    change (specialUnitarySphereMap 1 _).val = _
    rw [coe_specialUnitarySphereMap]
    exact j_first (by decide) z v
  intro h
  apply hf.nonzero
  change (H₂ 3).map (TopCat.ofHom (j 1) ≫ Sign.col 1) = _
  rw [Functor.map_comp, h, Limits.zero_comp]

theorem j2_nonzero : (H₂ 5).map (TopCat.ofHom (j 2)) ≠ 0 := by
  have hf : ColumnFormula ((Sign.col 2).hom.comp (j 2)) := by
    intro z v
    change (specialUnitarySphereMap 2 _).val = _
    rw [coe_specialUnitarySphereMap]
    exact j_first (by decide) z v
  intro h
  apply hf.nonzero
  change (H₂ 5).map (TopCat.ofHom (j 2) ≫ Sign.col 2) = _
  rw [Functor.map_comp, h, Limits.zero_comp]

theorem j3_nonzero : (H₂ 7).map (TopCat.ofHom (j 3)) ≠ 0 := by
  have hf : ColumnFormula ((Sign.col 3).hom.comp (j 3)) := by
    intro z v
    change (specialUnitarySphereMap 3 _).val = _
    rw [coe_specialUnitarySphereMap]
    exact j_first (by decide) z v
  intro h
  apply hf.nonzero
  change (H₂ 7).map (TopCat.ofHom (j 3) ≫ Sign.col 3) = _
  rw [Functor.map_comp, h, Limits.zero_comp]

open Matrix ComplexProjectiveSpace SU4.Line

def shift (v : Sign.S (n+1)) : Sign.S (n+2) :=
  ⟨LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.succEmb _) v.val, by
    rw [mem_sphere_zero_iff_norm,LinearIsometry.norm_map,mem_sphere_zero_iff_norm.mp v.property]⟩

@[simp] theorem shift_zero (v : Sign.S (n+1)) : (shift v).val 0 = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero (f := Fin.succEmb (n+1))
    (by rintro ⟨a,h⟩; exact Fin.succ_ne_zero a h) _

@[simp] theorem shift_succ (v : Sign.S (n+1)) (i : Fin (n+1)) :
    (shift v).val i.succ = v.val i :=
  LinearIsometry.piLpExtendByZero_apply_apply (Fin.succEmb (n+1)) v.val i

def raiseLine (n : ℕ) : C(CP n,CP (n+1)) where
  toFun := ComplexProjectiveSpace.lift n (fun v => mk (n+1) (shift v)) (by
    intro c v
    have hs : shift (c • v) = c • shift v := Subtype.ext
      (LinearIsometry.map_smul (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.succEmb _))
        (c : ℂ) v.val)
    rw [hs,mk_smul])
  continuous_toFun := by
    apply (isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.mpr
    simp only [Function.comp_def,ComplexProjectiveSpace.lift_mk]
    apply (continuous_mk _).comp
    exact ((LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.succEmb _)).continuous.comp
      continuous_subtypeVal).subtype_mk _

def raise (n : ℕ) : C(Circle × CP n,Circle × CP (n+1)) :=
  ⟨fun x => (x.1,raiseLine n x.2), by fun_prop⟩

theorem raise_mk (z : Circle) (v : Sign.S (n+1)) :
    raise n (z,mk n v) = (z,mk (n+1) (shift v)) := by
  simp only [raise,ContinuousMap.coe_mk,raiseLine,ComplexProjectiveSpace.lift_mk]

theorem j_entry (z : Circle) (v : Sign.S (n+1)) (i k : Fin (n+1)) :
    (j n (z,mk n v)).val i k =
      ((if i = k then 1 else 0) + ((z : ℂ)-1) * (v.val i * star (v.val k))) *
        (if k = Fin.last n then ↑z⁻¹ else 1) := by
  let M := rotate z (line n (mk n v))
  let N := rotate z⁻¹ (coord (Fin.last n))
  have e (l : Fin (n+1)) :
      N l k = if l = k then (if k = Fin.last n then ↑z⁻¹ else (1 : ℂ)) else 0 := by
    by_cases hk : k = Fin.last n
    · subst k
      simp [N,rotate,coord,vecMulVec_apply,Pi.single_apply,Matrix.one_apply]
      split <;> simp
    · simp [N,rotate,coord,vecMulVec_apply,Pi.single_apply,hk,Matrix.one_apply]
  change (M * N) i k = _
  simp only [Matrix.mul_apply,e,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [M,rotate,line,ComplexProjectiveSpace.lift_mk,ray,vecMulVec_apply,Matrix.one_apply]

@[simp] theorem j_shift_entry (z : Circle) (v : Sign.S (n+1)) (i k : Fin (n+1)) :
    (j (n+1) (z,mk (n+1) (shift v))).val i.succ k.succ =
    (j n (z,mk n v)).val i k := by
  rw [j_entry,j_entry,← Fin.succ_last]
  simp

@[simp] theorem j_shift_left (z : Circle) (v : Sign.S (n+1)) (k : Fin (n+1)) :
    (j (n+1) (z,mk (n+1) (shift v))).val 0 k.succ = 0 := by
  simp [j_entry,(Fin.succ_ne_zero k).symm]

@[simp] theorem j_shift_right (z : Circle) (v : Sign.S (n+1)) (i : Fin (n+1)) :
    (j (n+1) (z,mk (n+1) (shift v))).val i.succ 0 = 0 := by
  simp [j_entry]

@[simp] theorem j_shift_origin (z : Circle) (v : Sign.S (n+1)) :
    (j (n+1) (z,mk (n+1) (shift v))).val 0 0 = 1 := by
  simp [j_entry,← Fin.succ_last,(Fin.succ_ne_zero (Fin.last n)).symm]

theorem restrict1 :
    TopCat.ofHom (raise 1) ≫ TopCat.ofHom (j 2) = TopCat.ofHom (j 1) ≫ Sign.block 2 := by
  ext ⟨z,P⟩ : 1
  obtain ⟨v,rfl⟩ := mk_surjective _ P
  change j (1+1) (raise 1 (z,mk 1 v)) = Sign.block 2 (j 1 (z,mk 1 v))
  rw [raise_mk,Sign.block_apply]
  apply Subtype.ext
  ext i k
  induction i using Fin.cases <;> induction k using Fin.cases <;>
    simp only [j_shift_entry,j_shift_left,j_shift_right,j_shift_origin]
  all_goals
    have e (l : Fin 2) : l.succ = Fin.natAdd 1 l := Fin.ext (Nat.add_comm _ _)
    have e₀ : (0 : Fin 3) = Fin.castAdd 2 (0 : Fin 1) := rfl
    simp only [e,e₀,specialUnitaryGroup.fromBlocksOne_apply_natAdd_natAdd,
      specialUnitaryGroup.fromBlocksOne_apply_castAdd_castAdd,
      specialUnitaryGroup.fromBlocksOne_apply_natAdd_castAdd,
      specialUnitaryGroup.fromBlocksOne_apply_castAdd_natAdd,ite_true]

theorem restrict2 :
    TopCat.ofHom (raise 2) ≫ TopCat.ofHom (j 3) = TopCat.ofHom (j 2) ≫ Sign.block 3 := by
  ext ⟨z,P⟩ : 1
  obtain ⟨v,rfl⟩ := mk_surjective _ P
  change j (2+1) (raise 2 (z,mk 2 v)) = Sign.block 3 (j 2 (z,mk 2 v))
  rw [raise_mk,Sign.block_apply]
  apply Subtype.ext
  ext i k
  induction i using Fin.cases <;> induction k using Fin.cases <;>
    simp only [j_shift_entry,j_shift_left,j_shift_right,j_shift_origin]
  all_goals
    have e (l : Fin 3) : l.succ = Fin.natAdd 1 l := Fin.ext (Nat.add_comm _ _)
    have e₀ : (0 : Fin 4) = Fin.castAdd 3 (0 : Fin 1) := rfl
    simp only [e,e₀,specialUnitaryGroup.fromBlocksOne_apply_natAdd_natAdd,
      specialUnitaryGroup.fromBlocksOne_apply_castAdd_castAdd,
      specialUnitaryGroup.fromBlocksOne_apply_natAdd_castAdd,
      specialUnitaryGroup.fromBlocksOne_apply_castAdd_natAdd,ite_true]

theorem nonzero_of_restriction {X Y Z W : TopCat.{0}} {k : ℕ}
    {r : X ⟶ Y} {s : Z ⟶ W} {g : X ⟶ Z} {h : Y ⟶ W} (he : r ≫ h = g ≫ s)
    (hs : Mono ((H₂ k).map s)) (hg : (H₂ k).map g ≠ 0) : (H₂ k).map h ≠ 0 := by
  intro hh
  apply hg
  rw [← cancel_mono ((H₂ k).map s), ← Functor.map_comp, ← he,Functor.map_comp,hh,
    Limits.zero_comp,Limits.comp_zero]

theorem j3_three : (H₂ 3).map (TopCat.ofHom (j 3)) ≠ 0 :=
  nonzero_of_restriction restrict2 (by
    have := Sign.blockIsoOver K (m := 3) (n := 3) (by decide)
    infer_instance)
    (nonzero_of_restriction restrict1 (by
      have := Sign.blockIsoOver K (m := 3) (n := 2) (by decide)
      infer_instance) j1_nonzero)

theorem j3_five : (H₂ 5).map (TopCat.ofHom (j 3)) ≠ 0 :=
  nonzero_of_restriction restrict2 (by
    have := Sign.blockIsoOver K (m := 5) (n := 3) (by decide)
    infer_instance) j2_nonzero

theorem epi_to_field {X Y : ModuleCat.{0} K} {f : X ⟶ Y} (e : Y ≅ ModuleCat.of K K)
    (hf : f ≠ 0) : Epi f := by
  have hne : ∃ x, e.toLinearEquiv (f.hom x) ≠ 0 := by
    by_contra! h
    apply hf
    apply ModuleCat.hom_ext
    ext x
    apply e.toLinearEquiv.injective
    rw [h, ModuleCat.hom_zero,LinearMap.zero_apply,map_zero]
  obtain ⟨x,hx⟩ := hne
  rw [ModuleCat.epi_iff_surjective]
  intro y
  let a : K := e.toLinearEquiv (f.hom x)
  let b : K := e.toLinearEquiv y
  refine ⟨(b / a) • x,e.toLinearEquiv.injective ?_⟩
  change e.toLinearEquiv (f.hom ((b / a) • x)) = _
  rw [map_smul,map_smul]
  exact div_mul_cancel₀ b hx

attribute [local instance 1100] ModuleCat.instLinear

abbrev test (m : ℕ) := Cohomology.pull K (singMap (j 3)) m

theorem detects {m : ℕ} (hm : Bundle.supported m)
    (h : (H₂ m).map (TopCat.ofHom (j 3)) ≠ 0) : Function.Injective (test m) := by
  have he := epi_to_field (Bundle.homologyIso K hm) h
  intro x y e
  apply (Compare.equiv K G m).injective
  apply ((TopCat.of G).singularKronecker_bijective_of_projective_homology_lt
    (R := ModuleCat.of K K) (ModuleCat.of K K) m (fun i _ => Bundle.projective K i)).injective
  rw [← cancel_epi ((H₂ m).map (TopCat.ofHom (j 3)))]
  have eq := congrArg (Compare.equiv K (Circle × CP 3) m) e
  unfold test at eq
  rw [Compare.natural,Compare.natural] at eq
  have eq' := congrArg ((TopCat.of (Circle × CP 3)).singularKronecker
    (R := ModuleCat.of K K) (M := ModuleCat.of K K) K m) eq
  rw [TopCat.singularKronecker_naturality,TopCat.singularKronecker_naturality] at eq'
  exact eq'

theorem detects3 : Function.Injective (test 3) :=
  detects (by unfold Bundle.supported; decide) j3_three

theorem detects5 : Function.Injective (test 5) :=
  detects (by unfold Bundle.supported; decide) j3_five

theorem detects7 : Function.Injective (test 7) :=
  detects (by unfold Bundle.supported; decide) j3_nonzero

end SU4.Rotation
