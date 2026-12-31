module

public import SU4.Conjugation
public import SU4.Projective
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

/-!
# Families of rotations parametrized by complex projective space

The map from the circle times CPⁿ rotates the moving line and compensates
on the last coordinate. The first column differs from the first basis
vector by a scalar multiple of a representative of the moving line.
If the difference is nonzero, it determines both the line and the phase.
-/

@[expose] public section
noncomputable section
open Matrix TauCeti Metric
namespace SU4.Rotation

abbrev CP := ComplexProjectiveSpace
open ComplexProjectiveSpace
variable {n : ℕ}

open SU4.Line

def ray (v : Sign.S (n+1)) : Lines (n+1) :=
  ⟨vecMulVec v.val.ofLp (star v.val.ofLp),v.val.ofLp,by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      mem_sphere_zero_iff_norm.mp v.property]
    simp, rfl⟩

theorem ray_smul (c : sphere (0 : ℂ) 1) (v : Sign.S (n+1)) : ray (c • v) = ray v := by
  have h : (c.val : ℂ) * star c.val = 1 := by
    let z : Circle := c
    change (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  apply Subtype.ext
  ext i j
  change (c.val * v.val i) * star (c.val * v.val j) = v.val i * star (v.val j)
  rw [star_mul]
  linear_combination v.val i * star (v.val j) * h

def line (n : ℕ) : C(CP n,Lines (n+1)) where
  toFun := ComplexProjectiveSpace.lift n ray ray_smul
  continuous_toFun := by
    apply (isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.mpr
    simp only [Function.comp_def, ComplexProjectiveSpace.lift_mk, ray]
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    simp only [vecMulVec_apply, Pi.star_apply]
    fun_prop

def j (n : ℕ) : C(Circle × CP n,Sign.SU (n+1)) where
  toFun x := ⟨rotate x.1 (line n x.2) * rotate x.1⁻¹ (coord (Fin.last n)), by
    apply mem_specialUnitaryGroup_iff.mpr
    refine ⟨mul_mem (unitary_rotate _ _) (unitary_rotate _ _), ?_⟩
    rw [det_mul, det_rotate, det_rotate, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold rotate
    fun_prop

@[simp] theorem j_one (P : CP n) : j n (1,P) = 1 := by
  apply Subtype.ext
  simp [j,rotate]

def pole (n : ℕ) : Sign.S (n+1) :=
  ⟨PiLp.single 2 0 1,mem_sphere_zero_iff_norm.mpr (by rw [PiLp.norm_single,norm_one])⟩

def coeff (z : Circle) (v : Sign.S (n+1)) : ℂ := ((z : ℂ)-1) * star (v.val 0)

theorem j_first (hn : n ≠ 0) (z : Circle) (v : Sign.S (n+1)) :
    WithLp.toLp 2 ((j n (z,mk n v)).val.col 0) = (pole n).val + coeff z v • v.val := by
  apply PiLp.ext
  intro i
  let M := rotate z (line n (mk n v))
  let N := rotate z⁻¹ (coord (Fin.last n))
  have e (k : Fin (n+1)) : N k 0 = (1 : Mat (n+1)) k 0 := by
    simp [N,rotate,coord,vecMulVec_apply,Pi.single_apply,(Fin.last_ne_zero hn).symm]
  change (M * N) i 0 = _
  rw [Matrix.mul_apply]
  simp_rw [e]
  rw [← Matrix.mul_apply,Matrix.mul_one]
  simp only [M, line,ContinuousMap.coe_mk,ComplexProjectiveSpace.lift_mk]
  simp [rotate,ray,vecMulVec_apply,pole,coeff,Matrix.one_apply,PiLp.single_apply]
  ring

theorem same_line {v w : Sign.S (n+1)} {a b : ℂ} (ha : a ≠ 0)
    (h : a • v.val = b • w.val) : mk n v = mk n w := by
  have e : (b/a) • w.val = v.val := by
    rw [div_eq_inv_mul, mul_smul, ← h,inv_smul_smul₀ ha]
  have H := congrArg norm e
  rw [norm_smul,mem_sphere_zero_iff_norm.mp v.property,
    mem_sphere_zero_iff_norm.mp w.property,mul_one] at H
  exact (mk_eq_mk_iff n v w).mpr
    ⟨⟨b/a,mem_sphere_zero_iff_norm.mpr H⟩,Subtype.ext e⟩

def ColumnFormula (f : C(Circle × CP n,Sign.S (n+1))) : Prop :=
  ∀ (z : Circle) (v : Sign.S (n+1)),
    (f (z,mk n v)).val = (pole n).val + coeff z v • v.val

variable {f : C(Circle × CP n,Sign.S (n+1))}

theorem ColumnFormula.inj (hf : ColumnFormula f) :
    Set.InjOn f (f ⁻¹' {pole n}ᶜ) := by
  rintro ⟨z,P⟩ hx ⟨t,Q⟩ _ e
  obtain ⟨v,rfl⟩ := mk_surjective n P
  obtain ⟨w,rfl⟩ := mk_surjective n Q
  have ha : coeff z v ≠ 0 := by
    intro h
    apply hx
    exact Subtype.ext (by rw [hf z v,h,zero_smul,add_zero])
  have hP : mk n v = mk n w := by
    apply same_line ha (b := coeff t w)
    exact add_left_cancel ((hf z v).symm.trans ((congrArg Subtype.val e).trans (hf t w)))
  rw [← hP] at e ⊢
  have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp v.property]
    exact one_ne_zero)
  have hc : coeff z v = coeff t v := by
    apply smul_left_injective ℂ hv
    exact add_left_cancel ((hf z v).symm.trans ((congrArg Subtype.val e).trans (hf t v)))
  have hz : z = t := Subtype.ext (sub_left_inj.mp
    (mul_right_cancel₀ (right_ne_zero_of_mul ha) hc))
  rw [hz]

theorem ColumnFormula.moves (hf : ColumnFormula f) :
    f (-1,mk n (pole n)) ≠ pole n := by
  intro h
  have e := congrArg (fun v : Sign.S (n+1) => v.val 0) h
  change (f _).val 0 = _ at e
  rw [hf] at e
  norm_num [pole, coeff,PiLp.single_apply] at e

end SU4.Rotation
