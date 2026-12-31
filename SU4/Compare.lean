module

public import SU4.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

/-!
# Comparing singular cohomology models

Both complexes use all singular simplices. Evaluating a linear cochain on each
simplex identifies their differentials. We descend this comparison through both
quotients, so that the cohomological definition of degree remains unchanged.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped Simplicial

namespace SU4.Compare
open Cohomology

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

abbrev K := (TopCat.of X).singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
abbrev TC (n : ℕ) :=
  (TopCat.of X).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) n

def values (n : ℕ) : (K R X).X n ≃+ Cochain R (Sing X) n :=
  (TauCeti.cochainValuesEquiv R (ModuleCat.of R R) (Sing X) n).toAddEquiv

theorem values_d (n : ℕ) (x : (K R X).X n) :
    values R X (n+1) ((K R X).d n (n+1) x) = d R (Sing X) n (values R X n x) := by
  funext σ
  rw [d_apply]
  refine (TauCeti.cochainValuesEquiv_linearYonedaObj_d R (ModuleCat.of R R) (Sing X)
    n x σ).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ) ^ i.val • (values R X n x ((Sing X).δ i σ)) = _
  simp [zsmul_eq_mul]

/-- Evaluate a categorical cocycle. -/
def evalCycles (n : ℕ) : (K R X).cycles n →+ Cycles R (Sing X) n :=
  ((values R X n).toAddMonoidHom.comp ((K R X).iCycles n).hom.toAddMonoidHom).codRestrict _
    fun z => by
      change d R (Sing X) n (values R X n ((K R X).iCycles n z)) = 0
      rw [← values_d, HomologicalComplex.moduleCat_d_iCycles_apply, map_zero]

theorem evalCycles_val {n : ℕ} (z : (K R X).cycles n) :
    (evalCycles R X n z).val = values R X n ((K R X).iCycles n z) := rfl

def cycles (n : ℕ) : (K R X).cycles n ≃+ Cycles R (Sing X) n :=
  AddEquiv.ofBijective (evalCycles R X n) (by
    constructor
    · intro a b h
      exact (K R X).moduleCat_iCycles_injective n
        ((values R X n).injective (congrArg Subtype.val h))
    · intro a
      obtain ⟨x,hx⟩ := (values R X n).surjective a.val
      have hd : (K R X).d n (n+1) x = 0 := by
        apply (values R X (n+1)).injective
        rw [map_zero, values_d, hx]
        exact a.property
      refine ⟨(K R X).moduleCatCyclesMk x (n+1) (CochainComplex.next ℕ n) hd, Subtype.ext ?_⟩
      rw [evalCycles_val, HomologicalComplex.iCycles_moduleCatCyclesMk, hx])

theorem cycles_val {n : ℕ} (z : (K R X).cycles n) :
    (cycles R X n z).val = values R X n ((K R X).iCycles n z) := rfl

def classMap (n : ℕ) : Cycles R (Sing X) n →+ TC R X n :=
  ((K R X).homologyπ n).hom.toAddMonoidHom.comp (cycles R X n).symm.toAddMonoidHom

theorem classMap_zero (n : ℕ) (a : Cycles R (Sing X) n) :
    classMap R X n a = 0 ↔ a ∈ boundaries R (Sing X) n := by
  obtain ⟨z,rfl⟩ := (cycles R X n).surjective a
  change (K R X).homologyπ n ((cycles R X n).symm _) = 0 ↔ _
  rw [AddEquiv.symm_apply_apply]
  cases n with
  | zero =>
    rw [boundaries, AddSubgroup.mem_bot, map_eq_zero_iff _ (cycles R X 0).injective]
    exact ⟨(K R X).moduleCat_eq_zero_of_homologyπ_eq_zero (n := 0) (by simp) z,
      fun h => by rw [h,map_zero]⟩
  | succ n =>
    rw [HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _
      (CochainComplex.prev_nat_succ n)]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨values R X n y, Subtype.ext ?_⟩
      change d R (Sing X) n (values R X n y) = (cycles R X _ z).val
      rw [cycles_val, ← hy, values_d]
    · rintro ⟨f,hf⟩
      obtain ⟨y,rfl⟩ := (values R X n).surjective f
      refine ⟨y,(values R X (n+1)).injective ?_⟩
      rw [values_d]
      exact congrArg Subtype.val hf

/-- The comparison from the project's cohomology to Tau Ceti's. -/
def equiv (n : ℕ) : Cohomology.H R (Sing X) n ≃+ TC R X n :=
  let f := QuotientAddGroup.lift (boundaries R (Sing X) n) (classMap R X n)
    (fun a ha => (classMap_zero R X n a).mpr ha)
  AddEquiv.ofBijective f (by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      intro x
      obtain ⟨a,rfl⟩ := exists_cycle x
      exact fun ha => (QuotientAddGroup.eq_zero_iff a).mpr ((classMap_zero R X n a).mp ha)
    · intro x
      obtain ⟨z,rfl⟩ := (K R X).moduleCat_homologyπ_surjective n x
      refine ⟨ofCycle R (Sing X) n (cycles R X n z), ?_⟩
      change (K R X).homologyπ n ((cycles R X n).symm (cycles R X n z)) = _
      rw [AddEquiv.symm_apply_apply])

theorem equiv_cycle {n : ℕ} (z : (K R X).cycles n) :
    equiv R X n (ofCycle R (Sing X) n (cycles R X n z)) = (K R X).homologyπ n z := by
  change (K R X).homologyπ n ((cycles R X n).symm (cycles R X n z)) = _
  rw [AddEquiv.symm_apply_apply]

theorem represent {n : ℕ} (x : Cohomology.H R (Sing X) n) :
    ∃ z : (K R X).cycles n, ofCycle R (Sing X) n (cycles R X n z) = x := by
  obtain ⟨a,rfl⟩ := exists_cycle x
  obtain ⟨z,rfl⟩ := (cycles R X n).surjective a
  exact ⟨z,rfl⟩

variable {X} {Y : Type} [TopologicalSpace Y]

theorem natural {n : ℕ} (f : C(X,Y)) (x : Cohomology.H R (Sing Y) n) :
    equiv R X n (Cohomology.pull R (singMap f) n x) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n (equiv R Y n x) := by
  obtain ⟨z,rfl⟩ := represent R Y x
  let φ : K R Y ⟶ K R X := TopCat.singularCochainComplexMap (TopCat.ofHom f)
  have h : pullCycle R (singMap f) n (cycles R Y n z) =
      cycles R X n (HomologicalComplex.cyclesMap φ n z) := by
    apply Subtype.ext
    rw [cycles_val, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    funext σ
    exact (TauCeti.cochainValuesEquiv_chainComplexMap R (ModuleCat.of R R) (Sing X)
      (singMap f) n ((K R Y).iCycles n z) σ).symm
  rw [pull_ofCycle, h, equiv_cycle, equiv_cycle]
  exact (HomologicalComplex.moduleCat_homologyMap_homologyπ φ n z).symm

open MonoidalCategory

attribute [local instance 1100] ModuleCat.instLinear

private theorem face {n : ℕ} (s p : ℕ) (h : s+p ≤ n) :
    interval s p h = SimplexCategory.subinterval s p h := by
  apply SimplexCategory.Hom.ext
  ext i
  exact Nat.add_comm s i.val

theorem equiv_cup {p q : ℕ} (a : SU4.H X p) (b : SU4.H X q) :
    equiv ℤ X (p+q) (cup a b) =
      (TopCat.of X).singularCup ℤ (λ_ (𝟙_ (ModuleCat ℤ))).inv (λ_ (𝟙_ (ModuleCat ℤ))).hom
        p q (p+q) rfl (equiv ℤ X p a) (equiv ℤ X q b) := by
  obtain ⟨x,rfl⟩ := represent ℤ X a
  obtain ⟨y,rfl⟩ := represent ℤ X b
  rw [cup_ofCycle, equiv_cycle ℤ X x, equiv_cycle ℤ X y]
  erw [TopCat.singularCup_homologyπ (TopCat.of X) ℤ
    (λ_ (𝟙_ (ModuleCat ℤ))).inv (λ_ (𝟙_ (ModuleCat ℤ))).hom p q (p+q) rfl x y]
  refine Eq.trans ?_ (equiv_cycle ℤ X _)
  apply congrArg (fun z => equiv ℤ X (p+q) (ofCycle ℤ (Sing X) (p+q) z))
  apply Subtype.ext
  rw [cycles_val, TauCeti.ChainComplex.iCycles_cupCycles]
  funext σ
  simp only [cupCycle, cupAt, cut, face, cycles_val]
  exact (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal (TopCat.of X)
    ℤ p q (p+q) rfl ((K ℤ X).iCycles p x) ((K ℤ X).iCycles q y) σ).symm

end SU4.Compare
