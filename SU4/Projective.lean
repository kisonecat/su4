module

public import SU4.Classification
public import SU4.Cartan
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
The suspended tautological line, in matrix form. We model complex lines in
ℂ⁴ by rank-one orthogonal projections and rotate one such line by z.
The inverse rotation on a fixed real line corrects the determinant.
-/
@[expose] public section
noncomputable section
open Matrix
namespace SU4.Line

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Lines (n : ℕ) := {P : Mat n // ∃ v : Fin n → ℂ, star v ⬝ᵥ v = 1 ∧ P = vecMulVec v (star v)}

variable {n : ℕ}

def coord (i : Fin n) : Lines n :=
  ⟨vecMulVec (Pi.single i 1) (star (Pi.single i 1)), Pi.single i 1, by simp, rfl⟩

theorem idem (P : Lines n) : P.val * P.val = P.val := by
  obtain ⟨v,hv,e⟩ := P.property
  rw [e,vecMulVec_mul_vecMulVec,hv,one_smul]

theorem hermitian (P : Lines n) : star P.val = P.val := by
  obtain ⟨v,_,e⟩ := P.property
  rw [e,star_eq_conjTranspose,conjTranspose_vecMulVec,star_star]

def rotate (z : Circle) (P : Lines n) : Mat n := 1 + ((z : ℂ) - 1) • P.val

theorem det_rotate (z : Circle) (P : Lines n) : (rotate z P).det = z := by
  obtain ⟨v,hv,e⟩ := P.property
  let u := ((z : ℂ) - 1) • v
  have h : vecMulVec u (star v) = replicateCol Unit u * replicateRow Unit (star v) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [vecMulVec_apply]
  unfold rotate
  rw [e,← smul_vecMulVec,h,det_one_add_replicateCol_mul_replicateRow]
  simp [u,dotProduct_smul,hv]

theorem unitary_rotate (z : Circle) (P : Lines n) : rotate z P ∈ unitaryGroup (Fin n) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  have hz : star (z : ℂ) * (z : ℂ) = 1 := by
    change (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have e : (star (z : ℂ)-1) + ((z : ℂ)-1) + ((z : ℂ)-1)*(star (z : ℂ)-1) = 0 := by
    linear_combination hz
  unfold rotate
  rw [star_add,star_one,star_smul,hermitian,star_sub,star_one,add_mul,one_mul,
    mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,idem,smul_smul,
    ← add_assoc,add_assoc (1 : Mat n),← add_smul,add_assoc (1 : Mat n),← add_smul,e,zero_smul,add_zero]

end SU4.Line

namespace SU4.Projective
export SU4.Line (idem hermitian rotate det_rotate unitary_rotate)

abbrev Mat := Line.Mat 4
abbrev Lines := Line.Lines 4

def base : Lines :=
  ⟨vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)), Pi.single 0 1, by simp, rfl⟩

def j : C(Circle × Lines,G) where
  toFun x := ⟨rotate x.1 x.2 * rotate x.1⁻¹ base, by
    apply mem_specialUnitaryGroup_iff.mpr
    refine ⟨mul_mem (unitary_rotate _ _) (unitary_rotate _ _), ?_⟩
    rw [det_mul, det_rotate, det_rotate, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold rotate
    fun_prop

theorem j_one (P : Lines) : j (1,P) = 1 := by
  apply Subtype.ext
  simp [j,rotate]

theorem j_base (z : Circle) : j (z,base) = 1 := by
  have e : rotate z⁻¹ base = star (rotate z base) := by
    unfold rotate
    rw [star_add,star_one,star_smul,hermitian,star_sub,star_one,Circle.coe_inv_eq_conj]
    rfl
  apply Subtype.ext
  change rotate z base * rotate z⁻¹ base = 1
  rw [e]
  exact mem_unitaryGroup_iff.mp (unitary_rotate z base)

def bar : C(Lines,Lines) where
  toFun P := ⟨P.val.map (starRingEnd ℂ), by
    obtain ⟨v,hv,e⟩ := P.property
    refine ⟨star v, by rw [star_star, dotProduct_comm, hv], ?_⟩
    rw [e]
    ext i j
    simp [vecMulVec_apply,mul_comm]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous fun P : Lines => (star P.val).transpose
    exact (continuous_star.comp continuous_subtypeVal).matrix_transpose

@[simp] theorem bar_base : bar base = base := by
  apply Subtype.ext
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [bar,base,vecMulVec_apply,hi,hj]

def flip : C(Circle × Lines,Circle × Lines) :=
  ⟨fun p => (p.1⁻¹,bar p.2),by fun_prop⟩

theorem rotate_bar (z : Circle) (P : Lines) :
    (rotate z P).map (starRingEnd ℂ) = rotate z⁻¹ (bar P) := by
  unfold rotate
  rw [Circle.coe_inv_eq_conj]
  ext i j
  simp [bar,Matrix.one_apply,apply_ite]

theorem equivariant : conjugate.comp j = j.comp flip := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (rotate x.1 x.2 * rotate x.1⁻¹ base).map (starRingEnd ℂ) =
    rotate x.1⁻¹ (bar x.2) * rotate (x.1⁻¹)⁻¹ base
  rw [Matrix.map_mul, rotate_bar, rotate_bar, bar_base]

abbrev T := Circle × Lines

def invertCircle : C(Circle,Circle) := ⟨fun z => z⁻¹,continuous_inv⟩

def odd3 (a : H Circle 1) (b : H Lines 2) : H T 3 :=
  Cohomology.cup (p := 1) (q := 2) (pull ContinuousMap.fst 1 a) (pull ContinuousMap.snd 2 b)

def odd5 (a : H Circle 1) (b : H Lines 2) : H T 5 :=
  Cohomology.cup (p := 3) (q := 2) (odd3 a b) (pull ContinuousMap.snd 2 b)

def odd7 (a : H Circle 1) (b : H Lines 2) : H T 7 :=
  Cohomology.cup (p := 5) (q := 2) (odd5 a b) (pull ContinuousMap.snd 2 b)

/-- Only the degree-one and degree-two signs on the factors are needed.
The remaining fields are integral cohomology computations. -/
structure LineClasses where
  a : H Circle 1
  b : H Lines 2
  invert : pull invertCircle 1 a = -a
  conjugateLine : pull bar 2 b = -b
  spans3 : Generates (odd3 a b)
  spans5 : Generates (odd5 a b)
  spans7 : Generates (odd7 a b)
  injective3 : Function.Injective (pull j 3)
  injective5 : Function.Injective (pull j 5)
  injective7 : Function.Injective (pull j 7)

private theorem sign_cup {p q : ℕ} {x : H T p} {y : H T q} {i k : ℤ}
    (hx : pull flip p x = i • x) (hy : pull flip q y = k • y) :
    pull flip (p+q) (Cohomology.cup x y) = (i*k) • Cohomology.cup x y := by
  have e : pull flip (p+q) (Cohomology.cup x y) =
      Cohomology.cup (pull flip p x) (pull flip q y) :=
    Cohomology.pull_cup (singMap flip) x y
  rw [e,hx,hy,Cohomology.cup_zsmul]

private theorem detect {n : ℕ} {k : ℤ} (inj : Function.Injective (pull j n))
    (h : HasMultiplier flip n k) (x : H G n) : pull conjugate n x = k • x := by
  apply inj
  rw [← pull_comp,equivariant,pull_comp,h.on_class,map_zsmul]

theorem LineClasses.signs (l : LineClasses) (u : Generators) : ConjugationSigns u := by
  have ha : pull flip 1 (pull (ContinuousMap.fst : C(T,Circle)) 1 l.a) =
      (-1 : ℤ) • pull ContinuousMap.fst 1 l.a := by
    rw [← pull_comp]
    change pull (invertCircle.comp ContinuousMap.fst) 1 l.a = _
    rw [pull_comp,l.invert,map_neg,neg_one_zsmul]
  have hb : pull flip 2 (pull (ContinuousMap.snd : C(T,Lines)) 2 l.b) =
      (-1 : ℤ) • pull ContinuousMap.snd 2 l.b := by
    rw [← pull_comp]
    change pull (bar.comp ContinuousMap.snd) 2 l.b = _
    rw [pull_comp,l.conjugateLine,map_neg,neg_one_zsmul]
  have h3 := sign_cup ha hb
  have h5 := sign_cup h3 hb
  have h7 := sign_cup h5 hb
  constructor
  · simpa using detect l.injective3 (k := 1) ⟨_,l.spans3,by simpa [odd7, odd5, odd3] using h3⟩ u.x3
  · simpa using detect l.injective5 (k := -1) ⟨_,l.spans5,by simpa [odd7, odd5, odd3] using h5⟩ u.x5
  · simpa using detect l.injective7 (k := 1) ⟨_,l.spans7,by simpa [odd7, odd5, odd3] using h7⟩ u.x7

theorem corollaryB_of_lines (u : Generators) (h : AxisTests)
    (l : LineClasses) (ops : ParityOperations) : CorollaryB :=
  corollaryB u h (l.signs u) ops


/-- A stronger projective-space calculation also detects the primary square.
The integral maps are then isomorphisms in degrees three and five. -/
structure Detection extends LineClasses where
  onto3 : Function.Surjective (pull j 3)
  onto5 : Function.Surjective (pull j 5)
  injectiveMod2Deg5 : Function.Injective (Cohomology.pull (ZMod 2) (singMap j) 5)

private theorem gen_of_pull {n : ℕ} {x : H G n} {y : H T n}
    (inj : Function.Injective (pull j n)) (hy : Generates y)
    (e : pull j n x = y) : Generates x := by
  constructor
  · intro k m h
    apply hy.1
    simpa only [map_zsmul,e] using congrArg (pull j n) (show k • x = m • x from h)
  · intro z
    obtain ⟨k,hk⟩ := hy.2 (pull j n z)
    exact ⟨k,inj (by change pull j n (k • x) = _; rw [map_zsmul,e]; exact hk)⟩

theorem Detection.squareHit (l : Detection) :
    ∃ (x : H G 3) (y : H G 5), Generates x ∧ Generates y ∧
      Square.sq2 (Sing G) (ρ 2 G 3 x) = ρ 2 G 5 y := by
  obtain ⟨x,hx⟩ := l.onto3 (odd3 l.a l.b)
  obtain ⟨y,hy⟩ := l.onto5 (odd5 l.a l.b)
  refine ⟨x,y,gen_of_pull l.injective3 l.spans3 hx,gen_of_pull l.injective5 l.spans5 hy,?_⟩
  apply l.injectiveMod2Deg5
  rw [← Square.natural, ← Cohomology.reduce_pull, ← Cohomology.reduce_pull]
  change Square.sq2 (Sing T) (ρ 2 T 3 (pull j 3 x)) = ρ 2 T 5 (pull j 5 y)
  rw [hx,hy]
  exact Square.cartan (pull (ContinuousMap.fst : C(T,Circle)) 1 l.a)
    (pull (ContinuousMap.snd : C(T,Lines)) 2 l.b)

/-- This route needs only the secondary operation as a cohomology-operation input. -/
theorem corollaryB_of_detection (u : Generators) (h : AxisTests)
    (l : Detection) (secondary : Operation 2 7) : CorollaryB :=
  corollaryB_of_lines u h l.toLineClasses ⟨l.squareHit,secondary⟩

end SU4.Projective
