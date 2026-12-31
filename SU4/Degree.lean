module

public import SU4.Cup
public import SU4.Arithmetic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-! Mapping degree and multidegree on continuous self-maps of SU(4). -/
@[expose] public section
noncomputable section
open scoped Simplicial
namespace SU4

abbrev G := Matrix.specialUnitaryGroup (Fin 4) ℂ
abbrev Self := C(G,G)

instance : ContinuousInv G where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp (continuous_subtypeVal (p := fun A => A ∈ G))

instance : IsTopologicalGroup G := {}

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- An integral generator identifies this group with ℤ, including injectivity. -/
def Generates (x : H X n) : Prop := Function.Bijective fun k : ℤ => k • x

/-- Degree in dimension n. Requiring an integral generator rules out vacuous
multipliers on zero or torsion groups. -/
def HasMultiplier (f : C(X,X)) (n : ℕ) (k : ℤ) : Prop :=
  ∃ x : H X n, Generates x ∧ pull f n x = k • x

variable {f g : C(X,X)} {k l : ℤ}

theorem HasMultiplier.on_class (h : HasMultiplier f n k) (y : H X n) :
    pull f n y = k • y := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨j,rfl⟩ := hx.2 y
  rw [map_zsmul, he, smul_comm]

theorem HasMultiplier.unique (h : HasMultiplier f n k) (h' : HasMultiplier f n l) :
    k = l := by
  obtain ⟨x,hx,he⟩ := h
  exact hx.1 (he.symm.trans (h'.on_class x))

theorem HasMultiplier.comp (hg : HasMultiplier g n l) (hf : HasMultiplier f n k) :
    HasMultiplier (g.comp f) n (l*k) := by
  obtain ⟨x,hx,he⟩ := hf
  exact ⟨x,hx,by rw [pull_comp, hg.on_class, map_zsmul, he, mul_smul]⟩

theorem Generates.exists_multiplier {x : H X n} (hx : Generates x) (f : C(X,X)) :
    ∃ k, HasMultiplier f n k := by
  obtain ⟨k,hk⟩ := hx.2 (pull f n x)
  exact ⟨k,x,hx,hk.symm⟩

theorem Generates.identity {x : H X n} (hx : Generates x) :
    HasMultiplier (ContinuousMap.id X) n 1 := ⟨x,hx,by simp⟩

/-- In odd dimensions the cocycle equation forces every cochain on a point
representing a class to vanish, since the alternating sum has an odd term count. -/
theorem point_odd (hn : Odd n) (x : H Unit n) : x = 0 := by
  obtain ⟨c,rfl⟩ := Cohomology.exists_cycle x
  have hc : c = 0 := by
    apply Subtype.ext
    funext t
    have : Subsingleton ((Sing Unit) _⦋n⦌) :=
      (TopCat.toSSetObjEquiv (TopCat.of Unit) _).injective.subsingleton
    have he := congrFun (show Cohomology.d ℤ (Sing Unit) n c.val = 0 from c.property)
      ((Sing Unit).σ 0 t)
    rw [Cohomology.d_apply, Pi.zero_apply] at he
    have e (i : Fin (n+2)) : (Sing Unit).δ i ((Sing Unit).σ 0 t) = t := Subsingleton.elim _ _
    have ho : ¬ Even (n + 2) := by
      rintro ⟨k,hk⟩
      obtain ⟨j,hj⟩ := hn
      omega
    simp only [e, ← Finset.sum_mul, Fin.sum_neg_one_pow, ite_eq_right ho, one_mul] at he
    exact he
  rw [hc,map_zero]

theorem pull_const_odd (hn : Odd n) (y : Y) (x : H Y n) :
    pull (ContinuousMap.const X y) n x = 0 := by
  let f := ContinuousMap.const X ()
  let g := ContinuousMap.const Unit y
  change pull (g.comp f) n x = 0
  rw [pull_comp, point_odd hn (pull g n x), map_zero]

end

abbrev HasDegree (f : Self) (k : ℤ) := HasMultiplier f 15 k

def HasMultidegree (f : Self) (t : Multi) : Prop :=
  HasMultiplier f 3 t.t3 ∧ HasMultiplier f 5 t.t5 ∧ HasMultiplier f 7 t.t7

def degrees : Set ℤ := {d | ∃ f : Self, HasDegree f d}

/-- The part of the integral exterior-algebra calculation used by the degree formula. -/
structure Generators where
  x3 : H G 3
  x5 : H G 5
  x7 : H G 7
  gen3 : Generates x3
  gen5 : Generates x5
  gen7 : Generates x7
  top : Generates (X := G) (n := 3+5+7)
    (Cohomology.cup (Cohomology.cup x3 x5) x7)

theorem Generators.exists_multidegree (u : Generators) (f : Self) :
    ∃ t, HasMultidegree f t := by
  obtain ⟨a,ha⟩ := u.gen3.exists_multiplier f
  obtain ⟨b,hb⟩ := u.gen5.exists_multiplier f
  obtain ⟨c,hc⟩ := u.gen7.exists_multiplier f
  exact ⟨⟨a,b,c⟩,ha,hb,hc⟩

theorem pull_cup {p q : ℕ} (f : Self) (x : H G p) (y : H G q) :
    pull f (p+q) (Cohomology.cup x y) =
      Cohomology.cup (pull f p x) (pull f q y) :=
  Cohomology.pull_cup (singMap f) x y

theorem HasMultidegree.degree (u : Generators) {f : Self} {t : Multi}
    (h : HasMultidegree f t) : HasDegree f t.product := by
  refine ⟨_, u.top, ?_⟩
  change pull f (3+5+7) _ = _
  rw [pull_cup, pull_cup, h.1.on_class, h.2.1.on_class, h.2.2.on_class,
    Cohomology.cup_zsmul, Cohomology.cup_zsmul]
  rfl

theorem Generators.zero_mem (u : Generators) : (0 : ℤ) ∈ degrees :=
  ⟨ContinuousMap.const G (1 : G), _, u.top, by rw [pull_const_odd (by decide), zero_smul]⟩

theorem Generators.one_mem (u : Generators) : (1 : ℤ) ∈ degrees :=
  ⟨_, u.top.identity⟩

end SU4
