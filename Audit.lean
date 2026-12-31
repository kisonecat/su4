module

import Lean
import SU4
import Solution

/-! Regression checks for the published statements and the concrete witnesses. -/
open SU4

example (d : ℤ) : (∃ t : Multi, t.admissible ∧ t.product = d) ↔ Odd d ∨ 8 ∣ d :=
  Multi.exists_product_iff d

example : Multi.exponents (-7) = (-3, 4) := by decide
example : Multi.exponents 0 = (1, 1) := by decide
example : Multi.exponents 16 = (3, -1) := by decide
example : Multi.exponents (-24) = (-2, 4) := by decide

example (f : C(G,G)) : ∃! d, HasDegree f d := existsUnique_degree f

example : ∃ x : H G 15, Generates x :=
  integralGenerator (by unfold Bundle.supported; decide)

example (x : H G 6) : x = 0 := cohomology_zero (by unfold Bundle.supported; decide) x

example : (0 : ℤ) ∈ degrees ∧ (1 : ℤ) ∈ degrees := ⟨SU4.zero_mem,SU4.one_mem⟩

example : (-8 : ℤ) ∈ degrees := by
  rw [show (-8 : ℤ) = (-2)^3 by decide]
  exact cube_mem (-2)

example : Generates (X := G) (n := 3+5+7)
    (Cohomology.cup (Cohomology.cup generators.x3 generators.x5) generators.x7) :=
  generators.top

example : HasDegree (diagonal 3 (-1)) 16 :=
  witness_hasDegree (d := 16) (Or.inr (by decide))

example : (-7 : ℤ) ∈ degrees := realization (Or.inl ⟨-4, by decide⟩)

example (d : ℤ) (hd : Odd d ∨ 8 ∣ d) : ∃ f : C(G,G), HasDegree f d :=
  realization hd

example (u : Generators) :
    Square.sq2 (Sing G) (ρ 2 G 3 u.x3) = ρ 2 G 5 u.x5 := squareHit u

example (f : C(G,G)) (t : Multi) (h : HasMultidegree f t) : t.t3 ≡ t.t5 [ZMOD 2] :=
  h.parity35

example (f : C(G,G)) (t : Multi) (h : HasMultidegree f t) : t.t3 ≡ t.t7 [ZMOD 2] :=
  h.parity37

example : (4 : ℤ) ∉ degrees := by
  intro h
  rcases necessity h with ⟨k,hk⟩ | he <;> omega

example : (-2 : ℤ) ∉ degrees := by
  intro h
  rcases necessity h with ⟨k,hk⟩ | he <;> omega

example (d : ℤ) : (∃ f : C(G,G), HasMultiplier f 15 d) ↔ Odd d ∨ 8 ∣ d :=
  SU4.main d

example : SU4.CorollaryB := SU4.main

example (d : ℤ) : (∃ f : C(SU4, SU4), degree f = d) ↔ Odd d ∨ 8 ∣ d :=
  SU4.selfMapDegrees d

-- Recover the original homology equation for each individual map.
open AlgebraicTopology CategoryTheory in
example (f : C(Matrix.specialUnitaryGroup (Fin 4) ℂ, Matrix.specialUnitaryGroup (Fin 4) ℂ))
    (d : ℤ) :
    degree f = d ↔
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 15).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f) = d • 𝟙 _ :=
  degree_eq_iff_homology f d

example : degree (diagonal 3 (-1)) = 16 := by
  rw [degree_eq_iff_hasDegree]
  exact witness_hasDegree (d := 16) (Or.inr (by decide))

-- Check the statement against the matrix group and the actual pullback
-- on the quotient of integral singular cocycles.
example (d : ℤ) :
    (∃ f : C(Matrix.specialUnitaryGroup (Fin 4) ℂ,Matrix.specialUnitaryGroup (Fin 4) ℂ),
      ∃ x : Cohomology.H ℤ (TopCat.toSSet.obj (TopCat.of G)) 15,
        Function.Bijective (fun n : ℤ => n • x) ∧
          Cohomology.pull ℤ (TopCat.toSSet.map (TopCat.ofHom f)) 15 x = d • x) ↔
    Odd d ∨ 8 ∣ d := SU4.main d

example (u : Generators) (h : AxisTests) (s : ConjugationSigns u)
    (ops : ParityOperations) (power : Operation 3 7) (b : SphereData u) (t : Multi) :
    (∃ f, HasMultidegree f t) ↔
      t.t3 ≡ t.t5 [ZMOD 2] ∧ t.t3 ≡ t.t7 [ZMOD 6] :=
  theoremA u h s ops power b t

#print axioms SU4.Multi.exists_product_iff
#print axioms SU4.Compare.equiv_cup
#print axioms SU4.integralGenerator
#print axioms SU4.existsUnique_degree
#print axioms SU4.axisTests
#print axioms SU4.generators
#print axioms SU4.power_degree
#print axioms SU4.conjugationSigns
#print axioms SU4.realization
#print axioms SU4.Rotation.detects7
#print axioms SU4.squareHit
#print axioms SU4.HasMultidegree.parity35
#print axioms SU4.Loops.card_six
#print axioms SU4.Loops.half_exists
#print axioms SU4.Loops.sq_half_ne
#print axioms SU4.Square4.natural
#print axioms SU4.Square4.cartan
#print axioms SU4.Loops.obstruction
#print axioms SU4.HasMultidegree.parity37
#print axioms SU4.necessity
#print axioms SU4.main
#print axioms SU4.hasDegree_iff_homology
#print axioms SU4.degree_eq_iff_homology
#print axioms SU4.selfMapDegrees
#print axioms SU4.corollaryB_of_secondary
#print axioms SU4.corollaryB_of_operations
#print axioms SU4.Square.cartan
#print axioms SU4.HasDegree.homotopic
#print axioms SU4.corollaryB
#print axioms SU4.theoremA
#print axioms SU4.Projective.corollaryB_of_detection

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Challenge then throwError "The proof must not import the Challenge"
    unless (`SU4).isPrefixOf mod || mod == `Solution do continue
    for name in data.constNames do
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
      checked := checked + 1
  if checked == 0 then throwError "No SU4 declarations found"
  logInfo m!"Checked the dependencies of {checked} declarations in SU4 and Solution."
