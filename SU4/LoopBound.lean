module

public import SU4.Detection
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.Topology.Homotopy.MappingPath.Between
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

/-!
# Bounding degree-six cohomology of the based loop space

In a fibration F → E → Sᵈ⁺¹, the exact sequence of (E,F) bounds the
rank of H_{q+d}(F) by the sum of the ranks of H_q(F) and H_{q+d}(E).
Below d the corresponding bound is just the rank for E.

Start with the contractible based path space over SU(4). Compose with
the first-column projection, then restrict over its fibre SU(3) and
repeat. The three sphere bases give bounds on ranks in degrees 2,4,6
of (0,0,1), then (0,1,1), then (1,2,3). The final fibre is the space
of based loops. Universal coefficients over the field with two elements
give the stated bound for cohomology.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicTopology Metric Module TauCeti
open TauCeti.TopCat
namespace SU4.Loops
open Rotation

abbrev U := ModuleCat.of K K

def Bound (M : ModuleCat.{0} K) (n : ℕ) : Prop := Module.Finite K M ∧ finrank K M ≤ n

theorem Bound.iso {M N : ModuleCat.{0} K} {n : ℕ} (h : Bound M n) (e : M ≅ N) :
    Bound N n := by
  have := h.1
  exact ⟨Module.Finite.equiv e.toLinearEquiv, e.toLinearEquiv.finrank_eq ▸ h.2⟩

theorem Bound.zero {M : ModuleCat.{0} K} (hz : IsZero M) : Bound M 0 := by
  have := ModuleCat.isZero_iff_subsingleton.mp hz
  exact ⟨inferInstance,le_of_eq finrank_zero_of_subsingleton⟩

theorem Bound.exact {S : ShortComplex (ModuleCat.{0} K)} {a b : ℕ}
    (he : S.Exact) (h₁ : Bound S.X₁ a) (h₃ : Bound S.X₃ b) :
    Bound S.X₂ (a+b) := by
  have h := S.moduleCat_exact_iff_range_eq_ker.mp he
  obtain ⟨f,hf⟩ := h₁
  obtain ⟨g,hg⟩ := h₃
  have : Module.Finite K S.g.hom.ker := h ▸
    (inferInstance : Module.Finite K S.f.hom.range)
  have := Module.Finite.equiv S.g.hom.quotKerEquivRange.symm
  have := Module.Finite.of_submodule_quotient S.g.hom.ker
  refine ⟨this,?_⟩
  rw [← S.g.hom.finrank_range_add_finrank_ker,← h,add_comm]
  exact Nat.add_le_add (S.f.hom.finrank_range_le.trans hf) (S.g.hom.range.finrank_le.trans hg)

abbrev size (E : TopCat.{0}) (q r : ℕ) := Bound ((H₂ q).obj E) r

theorem size.transport {E B : TopCat.{0}} {p : E ⟶ B} (hp : serreFibrations p)
    [PathConnectedSpace B] {x y : B} {q r : ℕ} (h : size (p.fiber x) q r) :
    size (p.fiber y) q r :=
  h.iso (asIso (fiberHomologyTransport hp U q (PathConnectedSpace.somePath x y)))

section Sphere

variable {d : ℕ} {E : TopCat.{0}} {p : E ⟶ TopCat.of (Sign.BallSphere (d+1))}
    [PathConnectedSpace (Sign.BallSphere (d+1))]
    (hp : serreFibrations p) (x : Sign.BallSphere (d+1))

include hp in
theorem below {q a : ℕ} (hq : q < d) (ha : size E q a) : size (p.fiber x) q a := by
  let h : Fintype.card (Fin (d+1+1)) = d+1+1 := Fintype.card_fin _
  let P := TopPair.ofSubset (p ⁻¹' {spherePolePoint h})
  have hr := Bound.zero (isZero_singularHomology_sphereFibration_of_lt h hp K
    (m := q+1) (by omega))
  have hb : size (p.fiber (spherePolePoint h)) q (0+a) :=
    Bound.exact (P.singularHomology_exact_subspace U (q+1) q rfl) hr ha
  rw [zero_add] at hb
  exact size.transport hp hb

include hp in
theorem step {q a b : ℕ} (hb : size (p.fiber x) q b) (ha : size E (q+d) a) :
    size (p.fiber x) (q+d) (b+a) := by
  let h : Fintype.card (Fin (d+1+1)) = d+1+1 := Fintype.card_fin _
  let P := TopPair.ofSubset (p ⁻¹' {spherePolePoint h})
  have ht : size (p.fiber (sphereTopCellCenter h)) q b := size.transport hp hb
  have hr := ht.iso (sphereFibrationSingularHomologyIso h hp K (by omega) q).symm
  have hh : size (p.fiber (spherePolePoint h)) (q+d) (b+a) :=
    Bound.exact (P.singularHomology_exact_subspace U (q+(d+1)) (q+d) rfl) hr ha
  exact size.transport hp hh

end Sphere

theorem sphereConnected (d : ℕ) : PathConnectedSpace (Sign.BallSphere (d+1)) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
    (one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)) _ zero_le_one)

structure Low (E : TopCat.{0}) (a b c : ℕ) : Prop where
  zero : size E 0 1
  two : size E 2 a
  four : size E 4 b
  six : size E 6 c

theorem seven {E : TopCat.{0}} {p : E ⟶ TopCat.of (Sign.BallSphere 7)}
    (hp : serreFibrations p) (x : Sign.BallSphere 7) (h : Low E 0 0 0) :
    Low (p.fiber x) 0 0 1 := by
  have := sphereConnected 6
  have h₀ := below (d := 6) hp x (by decide) h.zero
  exact ⟨h₀,below hp x (by decide) h.two,below hp x (by decide) h.four,
    step hp x h₀ h.six⟩

theorem five {E : TopCat.{0}} {p : E ⟶ TopCat.of (Sign.BallSphere 5)}
    (hp : serreFibrations p) (x : Sign.BallSphere 5) (h : Low E 0 0 1) :
    Low (p.fiber x) 0 1 1 := by
  have := sphereConnected 4
  have h₀ := below (d := 4) hp x (by decide) h.zero
  have h₂ := below (d := 4) hp x (by decide) h.two
  exact ⟨h₀,h₂,step hp x h₀ h.four,step hp x h₂ h.six⟩

theorem three {E : TopCat.{0}} {p : E ⟶ TopCat.of (Sign.BallSphere 3)}
    (hp : serreFibrations p) (x : Sign.BallSphere 3) (h : Low E 0 1 1) :
    Low (p.fiber x) 1 2 3 := by
  have := sphereConnected 2
  have h₀ := below (d := 2) hp x (by decide) h.zero
  have h₂ := step hp x h₀ h.two
  have h₄ := step hp x h₂ h.four
  exact ⟨h₀,h₂,h₄,step hp x h₄ h.six⟩

open Sign (SU)

theorem descend {E : TopCat.{0}} {n : ℕ} [NeZero n]
    {p : E ⟶ TopCat.of (SU (1+n))} (hp : serreFibrations p)
    {a b c : ℕ}
    (h : ∀ (f : E ⟶ TopCat.of (Sign.BallSphere (2*n+1))), serreFibrations f →
      ∀ x, Low (f.fiber x) a b c) :
    ∃ (D : TopCat.{0}) (q : D ⟶ TopCat.of (SU n)), serreFibrations q ∧ Low D a b c ∧
      (size (q.fiber 1) 6 3 → size (p.fiber 1) 6 3) := by
  let e : Sign.S (1+n) ≃ₜ Sign.BallSphere (2*n+1) :=
    sphereHomeomorphOfFinrankEq (by
      rw [finrank_real_of_complex,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
      omega)
  let s : TopCat.of (SU (1+n)) ⟶ TopCat.of (Sign.BallSphere (2*n+1)) :=
    Sign.col n ≫ (TopCat.isoOfHomeo e).hom
  have hs : serreFibrations s :=
    MorphismProperty.RespectsIso.postcomp serreFibrations _ _
      (specialUnitarySphereMap_mem_serreFibrations (𝕜 := ℂ) (n := n))
  let Y : Set (SU (1+n)) := s ⁻¹' {s 1}
  let t : Y ≃ₜ SU n :=
    (Homeomorph.setCongr (show Y = (Sign.col n) ⁻¹' {Sign.col n 1} from by
      ext x
      exact e.injective.eq_iff)).trans (specialUnitarySphereFiberHomeomorph ℂ n).symm
  let D := (p ≫ s).fiber (s 1)
  let r : D ⟶ TopCat.of Y := TopCat.ofHom (p.hom.restrictPreimage Y)
  let q : D ⟶ TopCat.of (SU n) := r ≫ (TopCat.isoOfHomeo t).hom
  have hq : serreFibrations q := MorphismProperty.RespectsIso.postcomp serreFibrations _ _
    (mem_serreFibrations_restrictPreimage hp Y)
  refine ⟨D,q,hq,h _ (serreFibrations.comp_mem p s hp hs) _,?_⟩
  intro hb
  let u : Y := ⟨1,rfl⟩
  let i : p.fiber 1 ≃ₜ q.fiber (t u) :=
    (p.hom.preimageSingletonHomeomorphFiber (Y := Y) (y := 1) rfl).trans
      (Homeomorph.setCongr (by ext x; exact t.injective.eq_iff.symm))
  have ha : size (q.fiber (t u)) 6 3 := size.transport hq hb
  exact ha.iso ((H₂ 6).mapIso (TopCat.isoOfHomeo i.symm))

theorem low_of_contractible (E : TopCat.{0}) [ContractibleSpace E] : Low E 0 0 0 := by
  have hu : Bound U 1 := ⟨inferInstance,le_of_eq (Module.finrank_self K)⟩
  exact ⟨hu.iso (asIso (E.singularHomology₀ε U)).symm,
    Bound.zero (isZero_singularHomologyFunctor_of_contractibleSpace U E (by decide)),
    Bound.zero (isZero_singularHomologyFunctor_of_contractibleSpace U E (by decide)),
    Bound.zero (isZero_singularHomologyFunctor_of_contractibleSpace U E (by decide))⟩

theorem six_of_contractible {E : TopCat.{0}} [ContractibleSpace E]
    {p : E ⟶ TopCat.of G} (hp : serreFibrations p) : size (p.fiber 1) 6 3 := by
  obtain ⟨D,q,hq,hD,iq⟩ := descend (n := 3) hp (fun _ h x => seven h x (low_of_contractible E))
  obtain ⟨C,r,hr,hC,ir⟩ := descend (n := 2) hq (fun _ h x => five h x hD)
  obtain ⟨B,s,_,hB,is⟩ := descend (n := 1) hr (fun _ h x => three h x hC)
  apply iq
  apply ir
  apply is
  have := Sign.one_trivial
  have e : s ⁻¹' {(1 : SU 1)} = Set.univ := Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
  exact hB.six.iso ((H₂ 6).mapIso (s.preimageIsoOfEqUniv e).symm)

abbrev Ω := Path (1 : G) 1

theorem six : size (TopCat.of Ω) 6 3 := by
  let c := ContinuousMap.const Unit (1 : G)
  let E := TopCat.of (MappingPathSpace c)
  let p : E ⟶ TopCat.of G := TopCat.ofHom (MappingPathSpace.endpoint c)
  have : ContractibleSpace E := (MappingPathSpace.homotopyEquiv c).symm.contractibleSpace
  have hp : serreFibrations p :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} c).mem_serreFibrations
  let e : p.fiber 1 ≃ₜ Ω :=
    (MappingPathFiber.endpointHomeomorph c 1).symm.trans
      (mappingPathFiberConstHomeomorphPath (1 : G) 1)
  exact (six_of_contractible hp).iso ((H₂ 6).mapIso (TopCat.isoOfHomeo e))

abbrev Six := Hmod 2 Ω 6

def dual : Six ≃+ ((H₂ 6).obj (TopCat.of Ω) →ₗ[K] K) :=
  (Compare.equiv K Ω 6).trans
    (((TopCat.of Ω).singularKroneckerEquivOfProjectiveHomology U U 6).trans
      (ModuleCat.homLinearEquiv (S := K))).toAddEquiv

instance : Finite Six := by
  have := six.1
  have : Finite ((H₂ 6).obj (TopCat.of Ω) →ₗ[K] K) := Module.finite_of_finite K
  exact Finite.of_injective _ dual.injective

theorem card_six : Nat.card Six ≤ 8 := by
  have := six.1
  rw [Nat.card_congr dual.toEquiv,Module.natCard_eq_pow_finrank (K := K),
    Module.finrank_linearMap,Module.finrank_self,mul_one,Nat.card_eq_fintype_card,ZMod.card]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) six.2).trans (by decide)

end SU4.Loops
