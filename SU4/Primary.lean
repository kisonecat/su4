module

public import SU4.Detection
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TauCeti.Geometry.Sphere.Circle

/-!
# The primary parity obstruction

Integral classes on the circle times CP³ split via the slant product.
The degree-three and degree-five generators are the suspensions of a
generator b in degree two and of its square. Detection modulo two and
the cochain calculation in SU4.Cartan now give Sq² x₃ = x₅ modulo two.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory TauCeti
attribute [local instance 1100] ModuleCat.instLinear

namespace SU4.Rotation

abbrev S₁ := TopCat.sphere.{0} 1
abbrev X := TopCat.of (CP 3)
abbrev U := 𝟙_ (ModuleCat.{0} ℤ)
abbrev T := ↥S₁ × CP 3

abbrev point : S₁ := sphereOneIsoCircleUnlifted.inv (1 : Circle)
abbrev E (Y : Type) [TopologicalSpace Y] (m : ℕ) :=
  TopCat.singularCohomologySphereProdSlantEquiv U (TopCat.of Y) (d := 0) point m

def θ : H S₁ 1 :=
  (Compare.equiv ℤ S₁ 1).symm (singularCohomologyTopCatSphereGenerator ℤ 0)

variable {Y : Type} [TopologicalSpace Y]

def suspend {m : ℕ} (b : H Y m) : H (↥S₁ × Y) (1+m) :=
  Cohomology.cup (pull ContinuousMap.fst 1 θ) (pull ContinuousMap.snd m b)

theorem suspension {m : ℕ} (b : H Y m) :
    E Y m (Compare.equiv ℤ (↥S₁ × Y) (m+1)
      (cast (congrArg (H (↥S₁ × Y)) (Nat.add_comm 1 m)) (suspend b))) =
      (0,Compare.equiv ℤ Y m b) := by
  apply (E Y m).symm.injective
  erw [LinearEquiv.symm_apply_apply]
  unfold E
  rw [TopCat.singularCohomologySphereProdSlantEquiv_symm_apply]
  simp only [map_zero, zero_add]
  have he {p q r : ℕ} (h : p+q = r) (x : H (↥S₁ × Y) p) (y : H (↥S₁ × Y) q) :
      Compare.equiv ℤ (↥S₁ × Y) r (cast (congrArg (H (↥S₁ × Y)) h) (Cohomology.cup x y)) =
        (TopCat.of (↥S₁ × Y)).singularCup ℤ (λ_ U).inv (λ_ U).hom p q r h
          (Compare.equiv ℤ (↥S₁ × Y) p x) (Compare.equiv ℤ (↥S₁ × Y) q y) := by
    subst r
    exact Compare.equiv_cup x y
  unfold suspend
  rw [he]
  unfold pull θ
  rw [Compare.natural,Compare.natural,AddEquiv.apply_symm_apply]
  rfl

theorem spans_square {b : H (CP 3) 2}
    (hb : Submodule.span ℤ {Compare.equiv ℤ (CP 3) 2 b} = ⊤) :
    Submodule.span ℤ {Compare.equiv ℤ (CP 3) (2+2) (Cohomology.cup (p:=2) (q:=2) b b)} = ⊤ := by
  have h := ComplexProjectiveSpace.span_of_one_pow_apply_eq_top (n := 3) (K := ℤ) hb 2
  rw [pow_two, TopCat.of_mul_of_evenSingularCohomology,DirectSum.of_eq_same] at h
  rw [Compare.equiv_cup]
  exact h

attribute [local instance 1100] Prod.instModule

theorem suspend_generates {i : ℕ} (hi : i ≤ 3) {b : H (CP 3) (2*i)}
    (hb : Submodule.span ℤ {Compare.equiv ℤ (CP 3) (2*i) b} = ⊤) :
    Generates (X := T) (n := 1+2*i) (suspend b) := by
  let e : Compare.TC ℤ (CP 3) (2*i) ≃ₗ[ℤ] ℤ := ComplexProjectiveSpace.singularCohomologyEquivSelf ℤ U hi
  let c := Compare.equiv ℤ (CP 3) (2*i) b
  have hu : IsUnit (e c : ℤ) :=
    (ComplexProjectiveSpace.span_singleton_eq_top_iff_isUnit (K := ℤ) hi).mp hb
  have hc : Function.Bijective (fun k : ℤ => k • c) := by
    constructor
    · intro j k h
      apply hu.mul_left_inj.mp
      have q := congrArg e h
      simpa only [map_zsmul, zsmul_eq_mul,Int.cast_id] using q
    · intro y
      obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp
        (show y ∈ Submodule.span ℤ {c} from hb.symm ▸ Submodule.mem_top)
      refine ⟨z,?_⟩
      exact (show z • c = _ by simpa only [Int.cast_id] using
        (Int.cast_smul_eq_zsmul ℤ z c).symm).trans hz
  have hZ : Subsingleton (X.singularCohomology U ℤ U (2*i+1)) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := 3) U U ⟨i,rfl⟩)
  let e' := (Compare.equiv ℤ T (2*i+1)).trans (E (CP 3) (2*i)).toAddEquiv
  have ht (x : H T (1+2*i)) (h : e' (cast (congrArg (H T) (Nat.add_comm 1 (2*i))) x) =
      (0,c)) : Generates x := by
    have he {n m : ℕ} (hm : n = m) (v : H T n) :
        Generates (X := T) (n := m) (cast (congrArg (H T) hm) v) → Generates v := by
      subst m
      exact id
    apply he (Nat.add_comm 1 (2*i))
    constructor
    · intro j k h'
      have hh := congrArg e' h'
      simp only [map_zsmul,h] at hh
      exact hc.1 (congrArg Prod.snd hh)
    · intro y
      obtain ⟨k,hk⟩ := hc.2 (e' y).2
      refine ⟨k,e'.injective ?_⟩
      rw [map_zsmul,h]
      exact Prod.ext (Subsingleton.elim _ _) hk
  exact ht _ (suspension b)

def reparam : C(T,Circle × CP 3) :=
  ⟨fun p => (sphereOneIsoCircleUnlifted.hom p.1,p.2),by fun_prop⟩

def family : C(T,G) := (j 3).comp reparam

theorem detect_family {m : ℕ} (h : Function.Injective (test m)) :
    Function.Injective (Cohomology.pull K (singMap family) m) := by
  let s : C(Circle × CP 3,T) :=
    ⟨fun p => (sphereOneIsoCircleUnlifted.inv p.1,p.2),by fun_prop⟩
  have he : family.comp s = j 3 := by
    ext p : 1
    change j 3 (sphereOneIsoCircleUnlifted.hom (sphereOneIsoCircleUnlifted.inv p.1),p.2) = _
    rw [Iso.inv_hom_id_apply]
  intro x y e
  apply h
  have hy := congrArg (Cohomology.pull K (singMap s) m) e
  rw [← Cohomology.pull_comp,← Cohomology.pull_comp] at hy
  have hg : singMap s ≫ singMap family = singMap (j 3) := by
    rw [← he]
    exact (TopCat.toSSet.map_comp _ _).symm
  rw [hg] at hy
  exact hy

theorem reduce_nonzero {Y : Type} [TopologicalSpace Y] {m : ℕ} {x : H Y m}
    (hx : Generates x) : ρ 2 Y m x ≠ 0 := by
  intro h
  have he := hx.congruent (p := 2) (by decide) (a := 1) (b := 0) (by simp [h])
  exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD ((2 : ℕ) : ℤ)]) he

theorem family_reduces {m : ℕ} (h : Function.Injective (test m))
    {x : H G m} {y : H T m} (hx : Generates x) (hy : Generates y) :
    Cohomology.pull K (singMap family) m (ρ 2 G m x) = ρ 2 T m y := by
  have ne : ρ 2 T m (pull family m x) ≠ 0 := by
    intro hh
    apply reduce_nonzero hx
    apply detect_family h
    rw [← Cohomology.reduce_pull,map_zero]
    exact hh
  rw [← Cohomology.reduce_pull]
  change ρ 2 T m (pull family m x) = _
  obtain ⟨k,hk⟩ := hy.2 (pull family m x)
  rcases Int.even_or_odd k with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact (ne ((Cohomology.reduce_eq_zero (by decide : 2 ≠ 0) _).mpr
      ⟨l • y,by rw [← hk,← mul_smul]; norm_num [two_mul]⟩)).elim
  · apply sub_eq_zero.mp
    rw [← map_sub]
    exact (Cohomology.reduce_eq_zero (by decide : 2 ≠ 0) _).mpr
      ⟨l • y,by
        simp only [← hk,add_zsmul,one_zsmul,add_sub_cancel_right,← mul_smul,Nat.cast_ofNat]⟩

theorem exists_generator :
    ∃ b : H (CP 3) 2, Submodule.span ℤ {Compare.equiv ℤ (CP 3) 2 b} = ⊤ := by
  obtain ⟨x,hx⟩ := ComplexProjectiveSpace.exists_span_singleton_eq_top (n := 3) (K := ℤ) 1
  exact ⟨(Compare.equiv ℤ (CP 3) 2).symm x,by rw [AddEquiv.apply_symm_apply]; exact hx⟩

theorem cartan_suspend (b : H Y 2) :
    Square.sq2 (Sing (↥S₁ × Y)) (ρ 2 (↥S₁ × Y) 3 (suspend b)) =
      ρ 2 (↥S₁ × Y) 5 (suspend (Cohomology.cup (p := 2) (q := 2) b b)) := by
  let a := pull (ContinuousMap.fst : C((↥S₁ × Y),S₁)) 1 θ
  let c := pull (ContinuousMap.snd : C((↥S₁ × Y),Y)) 2 b
  refine (Square.cartan a c).trans ?_
  unfold suspend
  rw [Products.pullCup, Products.assoc]
  rfl

end SU4.Rotation

namespace SU4

open Rotation

theorem squareHit (u : Generators) :
    Square.sq2 (Sing G) (ρ 2 G 3 u.x3) = ρ 2 G 5 u.x5 := by
  obtain ⟨b,hb⟩ := exists_generator
  have h3 := suspend_generates (i := 1) (b := b) (by decide) hb
  have h5 := suspend_generates (i := 2) (by decide) (b := Cohomology.cup (p:=2) (q:=2) b b)
    (spans_square hb)
  apply detect_family detects5
  rw [← Square.natural,family_reduces detects3 u.gen3 h3,family_reduces detects5 u.gen5 h5]
  exact cartan_suspend b

def primary : Operation 2 5 :=
  Operation.ofPrimary (Square.sq2 (Sing G)) (fun f => Square.natural (singMap f))
    ⟨_,_,generators.gen3,generators.gen5,squareHit generators⟩

theorem HasMultidegree.parity35 {f : Self} {t : Multi} (h : HasMultidegree f t) :
    t.t3 ≡ t.t5 [ZMOD 2] :=
  primary.modEq (by decide) h.1 h.2.1

theorem corollaryB_of_secondary (op : Operation 2 7) : CorollaryB :=
  corollaryB_of_operations
    ⟨⟨_,_,generators.gen3,generators.gen5,squareHit generators⟩,op⟩

end SU4
