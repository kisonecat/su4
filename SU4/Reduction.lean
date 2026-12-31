module

public import SU4.Degree
public import Mathlib.Data.ZMod.Basic

/-! Reduction of coefficients, including exactness at integral cohomology. -/
@[expose] public section
noncomputable section
open CategoryTheory

namespace SU4.Cohomology

variable {X Y : SSet.{0}} {p n : ℕ}

def modCochain (p : ℕ) (X : SSet.{0}) (n : ℕ) :
    Cochain ℤ X n →+ Cochain (ZMod p) X n where
  toFun a x := a x
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem mod_d (a : Cochain ℤ X n) :
    modCochain p X (n+1) (d ℤ X n a) = d (ZMod p) X n (modCochain p X n a) := by
  funext x
  simp [modCochain, d_apply]

def modCycle (p : ℕ) (X : SSet.{0}) (n : ℕ) :
    Cycles ℤ X n →+ Cycles (ZMod p) X n :=
  ((modCochain p X n).comp (Cycles ℤ X n).subtype).codRestrict _ fun a => by
    change d (ZMod p) X n (modCochain p X n a.val) = 0
    rw [← mod_d, show d ℤ X n a.val = 0 from a.property, map_zero]

theorem mod_boundaries (p : ℕ) (X : SSet.{0}) (n : ℕ) :
    boundaries ℤ X n ≤ (boundaries (ZMod p) X n).comap (modCycle p X n) := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨a,rfl⟩
    exact ⟨modCochain p X n a, Subtype.ext (mod_d a).symm⟩

def reduce (p : ℕ) (X : SSet.{0}) (n : ℕ) : H ℤ X n →+ H (ZMod p) X n :=
  QuotientAddGroup.map _ _ _ (mod_boundaries p X n)

theorem reduce_pull (f : X ⟶ Y) (x : H ℤ Y n) :
    reduce p X n (pull ℤ f n x) = pull (ZMod p) f n (reduce p Y n x) := by
  obtain ⟨a,rfl⟩ := exists_cycle x
  rfl

/-- Lift the primitive of a mod-p coboundary simplex by simplex. -/
private theorem lift_boundary {a : Cycles (ZMod p) X n}
    (ha : a ∈ boundaries (ZMod p) X n) :
    ∃ b ∈ boundaries ℤ X n, modCycle p X n b = a := by
  cases n with
  | zero =>
    exact ⟨0,zero_mem _,(map_zero _).trans (show a = 0 from ha).symm⟩
  | succ n =>
    obtain ⟨c,rfl⟩ := ha
    choose b hb using fun x => ZMod.intCast_surjective (c x)
    have e : modCochain p X n b = c := funext hb
    refine ⟨coboundary ℤ X n b, ⟨b,rfl⟩, Subtype.ext ?_⟩
    change modCochain p X _ (d ℤ X n b) = d (ZMod p) X n c
    rw [mod_d, e]

private theorem divide_cycle (hp : p ≠ 0) (a : Cycles ℤ X n) (ha : modCycle p X n a = 0) :
    ∃ b : Cycles ℤ X n, a = (p : ℤ) • b := by
  have dvd (x) : (p : ℤ) ∣ a.val x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrArg Subtype.val ha) x)
  choose b hb using dvd
  have e : a.val = (p : ℤ) • b := by
    funext x
    simp [hb]
  have closed : d ℤ X n b = 0 := by
    have h : d ℤ X n a.val = 0 := a.property
    rw [e, map_zsmul] at h
    funext x
    have h' := congrFun h x
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Pi.zero_apply] at h'
    exact (Int.mul_eq_zero.mp h').resolve_left (Int.natCast_ne_zero.mpr hp)
  exact ⟨⟨b,closed⟩,Subtype.ext e⟩

theorem reduce_eq_zero (hp : p ≠ 0) (x : H ℤ X n) :
    reduce p X n x = 0 ↔ ∃ y : H ℤ X n, x = (p : ℤ) • y := by
  constructor
  · obtain ⟨a,rfl⟩ := exists_cycle x
    intro h
    have ha : modCycle p X n a ∈ boundaries (ZMod p) X n :=
      (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨b,hb,e⟩ := lift_boundary ha
    obtain ⟨c,hc⟩ := divide_cycle hp (a-b) (by rw [map_sub,e,sub_self])
    refine ⟨ofCycle ℤ X n c, ?_⟩
    have hz : ofCycle ℤ X n b = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hb
    rw [← map_zsmul, ← hc, map_sub, hz, sub_zero]
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := exists_cycle y
    rw [← map_zsmul]
    have e : modCycle p X n ((p : ℤ) • a) = 0 := by
      apply Subtype.ext
      funext x
      change (((((p : ℤ) • a.val) x) : ℤ) : ZMod p) = 0
      simp
    change ofCycle (ZMod p) X n (modCycle p X n _) = 0
    rw [e,map_zero]

end SU4.Cohomology

namespace SU4
abbrev Hmod (p : ℕ) (X : Type) [TopologicalSpace X] (n : ℕ) :=
  Cohomology.H (ZMod p) (Sing X) n

variable {X : Type} [TopologicalSpace X] {p n : ℕ}

abbrev ρ (p : ℕ) (X : Type) [TopologicalSpace X] (n : ℕ) :=
  Cohomology.reduce p (Sing X) n

theorem Generates.congruent {x : H X n} (hx : Generates x) (hp : p ≠ 0)
    {a b : ℤ} (e : a • ρ p X n x = b • ρ p X n x) : a ≡ b [ZMOD (p : ℤ)] := by
  have h : ρ p X n ((b-a) • x) = 0 := by rw [map_zsmul, sub_smul, e, sub_self]
  obtain ⟨y,hy⟩ := (Cohomology.reduce_eq_zero hp _).mp h
  obtain ⟨k,rfl⟩ := hx.2 y
  rw [← mul_smul] at hy
  exact Int.modEq_iff_dvd.mpr ⟨k, hx.1 hy⟩

end SU4
