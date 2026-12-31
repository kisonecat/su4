module

public import SU4.Suspension
public import SU4.Cartan4

/-!
# Tests on CP³ and its square

The projective family determines a map β into the based loop space.
The pullbacks of u³ and w are nonzero modulo two, whereas Sq² vanishes
on reductions of integral degree-four classes on CP³.

On CP³ × CP³ multiply the loops in the two families. Pulling y back
adds a mixed term, the product of the two copies of β* u. Its Sq² is
nonzero by the Cartan formula and slanting by the generator of H₂(CP³).
Thus Sq² of the reduction of y is nonzero on the loop space itself.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory TauCeti
attribute [local instance 1100] ModuleCat.instLinear
namespace SU4.Loops
open Rotation

abbrev P := CP 3

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {m : ℕ}

def cube (a : H Y 2) : H Y 6 := Cohomology.cup (p := 4) (q := 2) (square a) a

theorem spans_cube {b : H P 2} (hb : Submodule.span ℤ {Compare.equiv ℤ P 2 b} = ⊤) :
    Submodule.span ℤ {Compare.equiv ℤ P 6 (cube b)} = ⊤ := by
  unfold cube
  erw [Compare.equiv_cup]
  exact ComplexProjectiveSpace.span_singularCup_eq_top (i := 2) (j := 1) (spans_square hb) hb

theorem genP {i : ℕ} (hi : i ≤ 3) {b : H P (2*i)}
    (hb : Submodule.span ℤ {Compare.equiv ℤ P (2*i) b} = ⊤) : Generates b := by
  have hs := suspend_generates hi hb
  have he (v : H P (2*i)) :
      slant P (2*i) (cast (congrArg (H (Cylinder P)) (Nat.add_comm 1 (2*i))) (suspend v)) = v :=
    unsuspend v
  let e : H (Cylinder P) (1+2*i) ≃+ H (Cylinder P) (2*i+1) :=
    AddEquiv.cast (Nat.add_comm 1 (2*i))
  constructor
  · intro j k hj
    apply hs.1
    have hv (l : ℤ) : suspend (l • b) = l • suspend b := by
      unfold suspend
      rw [map_zsmul]
      simpa using Cohomology.cup_zsmul
        (pull (ContinuousMap.fst : C(Cylinder P,S₁)) 1 θ) (pull ContinuousMap.snd (2*i) b) 1 l
    exact (hv j).symm.trans ((congrArg suspend hj).trans (hv k))
  · intro v
    obtain ⟨k,hk⟩ := hs.2 (suspend v)
    refine ⟨k,?_⟩
    have h := congrArg (slant P (2*i)) (congrArg e hk)
    rw [map_zsmul,map_zsmul] at h
    exact (congrArg (fun z => k • z) (he b).symm).trans (h.trans (he v))

theorem mod_map {k : ℕ} (f : H Y m →+ H Z k) {x y : H Y m}
    (h : ρ 2 Y m x = ρ 2 Y m y) : ρ 2 Z k (f x) = ρ 2 Z k (f y) := by
  rw [← sub_eq_zero,← map_sub] at h ⊢
  obtain ⟨z,hz⟩ := (Cohomology.reduce_eq_zero (by decide : 2 ≠ 0) _).mp h
  rw [← map_sub,hz,map_zsmul]
  exact (Cohomology.reduce_eq_zero (by decide : 2 ≠ 0) _).mpr ⟨_,rfl⟩

theorem mod_cup {p q : ℕ} {x x' : H Y p} {y y' : H Y q}
    (h : ρ 2 Y p x = ρ 2 Y p x') (k : ρ 2 Y q y = ρ 2 Y q y') :
    ρ 2 Y (p+q) (Cohomology.cup x y) = ρ 2 Y (p+q) (Cohomology.cup x' y') :=
  (mod_map (AddMonoidHom.mk' (fun a : H Y p => Cohomology.cup a y)
    (fun a b => Products.add_cup a b y)) h).trans
    (mod_map (AddMonoidHom.mk' _ (Products.cup_add x')) k)

theorem mod_twice (x : H Y m) : ρ 2 Y m ((2 : ℤ) • x) = 0 :=
  (Cohomology.reduce_eq_zero (by decide : 2 ≠ 0) _).mpr ⟨x,rfl⟩

theorem mod_plus (x : H Y m) : ρ 2 Y m x + ρ 2 Y m x = 0 := by
  rw [← map_add,← two_zsmul]
  exact mod_twice _

theorem mod_neg (x : H Y m) : ρ 2 Y m (-x) = ρ 2 Y m x := by
  rw [map_neg,← eq_neg_iff_add_eq_zero.mpr (mod_plus x)]

theorem twice_inj_tc (i : ℕ) (x : Compare.TC ℤ P i) (hx : (2 : ℤ) • x = 0) : x = 0 := by
  rcases Nat.even_or_odd i with ⟨k,he⟩|ho
  · obtain rfl : i = 2*k := he.trans (two_mul k).symm
    by_cases hk : k ≤ 3
    · let e : Compare.TC ℤ P (2*k) ≃ₗ[ℤ] ℤ :=
        ComplexProjectiveSpace.singularCohomologyEquivSelf ℤ Rotation.U hk
      apply e.injective
      have h := congrArg e hx
      rw [map_zsmul,map_zero,zsmul_eq_mul,Int.cast_id] at h
      rw [map_zero]
      omega
    · exact (ModuleCat.isZero_iff_subsingleton.mp
        (ComplexProjectiveSpace.isZero_singularCohomology_of_lt
          (n := 3) Rotation.U Rotation.U (by omega : 2*3 < 2*k))).elim _ _
  · exact (ModuleCat.isZero_iff_subsingleton.mp
      (ComplexProjectiveSpace.isZero_singularCohomology_of_odd
        (n := 3) Rotation.U Rotation.U ho)).elim _ _

theorem twice_inj {x y : H P m} (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y := by
  apply sub_eq_zero.mp
  apply (Compare.equiv ℤ P m).injective
  rw [map_zero]
  apply twice_inj_tc
  rw [← map_zsmul,zsmul_sub,h,sub_self,map_zero]

abbrev B := pull β 2 u

theorem β_u {b : H P 2} (hb : Submodule.span ℤ {Compare.equiv ℤ P 2 b} = ⊤) :
    ρ 2 P 2 B = ρ 2 P 2 b := by
  have h := family_reduces detects3 generators.gen3
    (suspend_generates (i:=1) (b := b) (by decide) hb)
  rw [← Cohomology.reduce_pull] at h
  unfold B u
  rw [σ_β]
  exact (mod_map (slant P 2) h).trans (congrArg (ρ 2 P 2) (unsuspend b))

theorem β_w_ne : ρ 2 P 6 (pull β 6 w) ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_generator
  have hc := spans_cube hb
  have h := family_reduces detects7 generators.gen7
    (suspend_generates (i:=3) (b := cube b) (by decide) hc)
  rw [← Cohomology.reduce_pull] at h
  unfold w
  rw [σ_β]
  have e : ρ 2 P 6 (slant P 6 (pull family 7 generators.x7)) = ρ 2 P 6 (cube b) :=
    (mod_map (slant P 6) h).trans (congrArg (ρ 2 P 6) (unsuspend (cube b)))
  rw [e]
  exact reduce_nonzero (genP (i:=3) (by decide) hc)

theorem β_cube_ne : ρ 2 P 6 (cube B) ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_generator
  have h := β_u hb
  have he : ρ 2 P 6 (cube B) = ρ 2 P 6 (cube b) := mod_cup (mod_cup h h) h
  rw [he]
  exact reduce_nonzero (genP (i:=3) (by decide) (spans_cube hb))

def sq (Y : Type) [TopologicalSpace Y] : H Y 4 →+ Hmod 2 Y 6 :=
  (Square4.sq2 (Sing Y)).comp (ρ 2 Y 4)

theorem sq_natural (f : C(Y,Z)) (x : H Z 4) :
    Cohomology.pull K (singMap f) 6 (sq Z x) = sq Y (pull f 4 x) := by
  unfold sq pull ρ
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Cohomology.reduce_pull,Square4.natural]

theorem sq_square (b : H Y 2) : sq Y (square b) = 0 :=
  (Square4.cartan b b).trans (mod_plus _)

theorem sq_P (x : H P 4) : sq P x = 0 := by
  obtain ⟨b,hb⟩ := exists_generator
  obtain ⟨k,hk⟩ := (genP (i := 2) (b := square b) (by decide) (spans_square hb)).2 x
  rw [← hk,map_zsmul,sq_square,smul_zero]

abbrev D := P × P
abbrev L (x : H P m) := pull (ContinuousMap.fst : C(D,P)) m x
abbrev R' (x : H P m) := pull (ContinuousMap.snd : C(D,P)) m x

theorem twice_inj_prod {x y : H D m} (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y := by
  apply sub_eq_zero.mp
  apply (Compare.equiv ℤ D m).injective
  rw [map_zero]
  apply TopCat.eq_zero_of_forall_singularSlant_eq_zero_of_isIso Rotation.U X X
    (λ_ Rotation.U).hom
  intro p q he z
  apply twice_inj_tc
  erw [← map_zsmul,← map_zsmul,zsmul_sub,h,sub_self,map_zero,map_zero]

abbrev ev2 : Compare.TC ℤ P 2 ≃ₗ[ℤ] ℤ := ComplexProjectiveSpace.singularCohomologyEquivSelf ℤ Rotation.U
  (i := 1) (n := 3) (by decide)

def σ₂ : H D 6 →+ H P 4 :=
  let z := (ComplexProjectiveSpace.singularHomologyIso Rotation.U
    (i := 1) (n := 3) (by decide)).inv (1 : ℤ)
  let f := TopCat.singularSlant ℤ Rotation.U X X (λ_ Rotation.U).hom 2 4 6 rfl z
  (Compare.equiv ℤ P 4).symm.toAddMonoidHom.comp
    (f.toAddMonoidHom.comp (Compare.equiv ℤ D 6).toAddMonoidHom)

theorem σ₂_apply (x : H D 6) :
    Compare.equiv ℤ P 4 (σ₂ x) =
      TopCat.singularSlant ℤ Rotation.U X X (λ_ Rotation.U).hom 2 4 6 rfl
        ((ComplexProjectiveSpace.singularHomologyIso Rotation.U
          (i := 1) (n := 3) (by decide)).inv (1 : ℤ)) (Compare.equiv ℤ D 6 x) :=
  (Compare.equiv ℤ P 4).apply_symm_apply _

theorem σ₂_cross (x : H P 2) (y : H P 4) :
    σ₂ (Cohomology.cup (p := 2) (q := 4) (L x) (R' y)) = (ev2 (Compare.equiv ℤ P 2 x) : ℤ) • y := by
  apply (Compare.equiv ℤ P 4).injective
  rw [σ₂_apply,map_zsmul]
  erw [Compare.equiv_cup (p:=2) (q:=4) (L x) (R' y)]
  unfold L R' pull
  rw [Compare.natural,Compare.natural]
  erw [TopCat.singularSlant_singularCup_singularCohomologyMap_fst_snd Rotation.U X X
    (p := 2) (q := 4) rfl]
  rw [TopCat.singularSlant_singularCross_leftUnitor]
  unfold ev2
  rw [ComplexProjectiveSpace.singularCohomologyEquivSelf_apply]
  let k : ℤ := X.singularKronecker (R := Rotation.U) (M := Rotation.U) ℤ 2
    (Compare.equiv ℤ P 2 x) ((ComplexProjectiveSpace.singularHomologyIso Rotation.U
      (i := 1) (n := 3) (by decide)).inv (1 : ℤ))
  have he := Int.cast_smul_eq_zsmul ℤ k (Compare.equiv ℤ P 4 y)
  rw [Int.cast_id] at he
  exact he

theorem σ₂_other (x : H P 4) (y : H P 2) :
    σ₂ (Cohomology.cup (p := 4) (q := 2) (L x) (R' y)) = 0 := by
  apply (Compare.equiv ℤ P 4).injective
  rw [σ₂_apply,map_zero]
  erw [Compare.equiv_cup (p:=4) (q:=2) (L x) (R' y)]
  unfold L R' pull
  rw [Compare.natural,Compare.natural]
  erw [TopCat.singularSlant_singularCup_singularCohomologyMap_fst_snd Rotation.U X X
    (p := 4) (q := 2) rfl]
  exact TopCat.singularSlant_singularCross_of_ne X X Rotation.U _ (p:=4) (q:=2) (p':=2) (q':=4)
    rfl rfl (by decide) _ _ _

def mixed (b : H P 2) : H D 4 := Cohomology.cup (p:=2) (q:=2) (L b) (R' b)

theorem mixed_formula (b : H P 2) :
    sq D (mixed b) = ρ 2 D 6 (Cohomology.cup (p:=4) (q:=2) (L (square b)) (R' b) +
      Cohomology.cup (p:=2) (q:=4) (L b) (R' (square b))) := by
  refine (Square4.cartan (L b) (R' b)).trans ?_
  rw [map_add]
  have e : Cohomology.cup (L b) (L b) = L (square b) := (Products.pullCup _ b b).symm
  have h : Cohomology.cup (R' b) (R' b) = R' (square b) := (Products.pullCup _ b b).symm
  rw [e,Products.assoc (L b) (R' b) (R' b),h]
  rfl

theorem mixed_generator {b : H P 2} (hb : Submodule.span ℤ {Compare.equiv ℤ P 2 b} = ⊤) :
    sq D (mixed b) ≠ 0 := by
  rw [mixed_formula]
  intro h
  rw [← map_zero (ρ 2 D 6)] at h
  have he := mod_map σ₂ h
  rw [map_add,σ₂_other,zero_add,σ₂_cross,map_zero,map_zero] at he
  have hu : IsUnit (ev2 (Compare.equiv ℤ P 2 b)) :=
    (ComplexProjectiveSpace.span_singleton_eq_top_iff_isUnit (i:=1) (n:=3) (K:=ℤ)
      (by decide)).mp hb
  have hn := reduce_nonzero (genP (b:=square b) (i:=2) (by decide) (spans_square hb))
  rcases Int.isUnit_iff.mp hu with hk|hk
  · rw [hk,one_zsmul] at he
    exact hn he
  · rw [hk,neg_one_zsmul,map_neg,neg_eq_zero] at he
    exact hn he

theorem mixed_ne : sq D (mixed B) ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_generator
  have e : ρ 2 D 4 (mixed B) = ρ 2 D 4 (mixed b) :=
    mod_cup (mod_map (pull (ContinuousMap.fst : C(D,P)) 2) (β_u hb))
      (mod_map (pull (ContinuousMap.snd : C(D,P)) 2) (β_u hb))
  exact (congrArg (Square4.sq2 (Sing D)) e).trans_ne (mixed_generator hb)

abbrev δ : C(D,Ω) := product (β.comp ContinuousMap.fst) (β.comp ContinuousMap.snd)

theorem δ_σ (h : DetectedOnAxes (m+1)) (hm : Even m) (x : H G (m+1)) :
    pull δ m (σ m x) = L (pull β m (σ m x)) + R' (pull β m (σ m x)) := by
  rw [δ,product_σ h hm,pull_comp,pull_comp]

theorem square_pull (g : C(Y,Z)) (x : H Z 2) :
    pull g 4 (square x) = square (pull g 2 x) := Products.pullCup _ _ _

theorem square_sum (a b : H Y 2) :
    square (a+b) = square a + square b + (2 : ℤ) • Cohomology.cup a b := by
  have e : Cohomology.cup b a = Cohomology.cup a b := by
    rw [Products.commute]
    norm_num
  unfold square
  rw [Products.add_cup,Products.cup_add,Products.cup_add,e,two_zsmul]
  abel

theorem δ_half {y : H Ω 4} (hy : square u - v = (2 : ℤ) • y) :
    pull δ 4 y = L (pull β 4 y) + R' (pull β 4 y) + mixed B := by
  have hu : pull δ 2 u = L B + R' B := δ_σ axisTests.three (by decide) _
  have hv : pull δ 4 v = L (pull β 4 v) + R' (pull β 4 v) :=
    δ_σ axisTests.five (by decide) _
  apply twice_inj_prod
  unfold L R' mixed
  rw [← map_zsmul,← hy,map_sub,square_pull,hu,hv,square_sum,
    zsmul_add,zsmul_add,← map_zsmul,← map_zsmul,← map_zsmul,← hy,← map_zsmul,← hy]
  simp only [B,L,R',map_sub,square_pull]
  abel

theorem sq_half_ne {y : H Ω 4} (hy : square u - v = (2 : ℤ) • y) : sq Ω y ≠ 0 := by
  intro h
  have h' := congrArg (Cohomology.pull K (singMap δ) 6) h
  rw [sq_natural,δ_half hy,map_add,map_add,map_zero] at h'
  unfold L R' at h'
  rw [← sq_natural ContinuousMap.fst, ← sq_natural ContinuousMap.snd,sq_P,map_zero,map_zero,zero_add,zero_add] at h'
  exact mixed_ne h'

end SU4.Loops
