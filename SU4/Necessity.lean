module

public import SU4.Square

/-!
Fowler–Kennedy §§2 and 4.2. The primary operations are composed with
reduction. The secondary operation is needed only on integral classes
in degree 3, where the paper argues it is additive and single-valued.
-/
@[expose] public section
noncomputable section
namespace SU4

abbrev pullMod (p : ℕ) (f : Self) (n : ℕ) :=
  Cohomology.pull (ZMod p) (singMap f) n

/-- The precise part of a cohomology operation needed on this space. -/
structure Operation (p n : ℕ) where
  act : H G 3 →+ Hmod p G n
  natural : ∀ (f : Self) x, act (pull f 3 x) = pullMod p f n (act x)
  detects : ∃ (x : H G 3) (y : H G n), Generates x ∧ Generates y ∧ act x = ρ p G n y

/-- Build the operation from a primary operation on mod-p cohomology. -/
def Operation.ofPrimary {p n : ℕ} (op : Hmod p G 3 →+ Hmod p G n)
    (nat : ∀ (f : Self) x, op (pullMod p f 3 x) = pullMod p f n (op x))
    (hit : ∃ (x : H G 3) (y : H G n),
      Generates x ∧ Generates y ∧ op (ρ p G 3 x) = ρ p G n y) : Operation p n where
  act := op.comp (ρ p G 3)
  natural f x := by
    change op (Cohomology.reduce p _ _ (Cohomology.pull ℤ (singMap f) 3 x)) = _
    rw [Cohomology.reduce_pull]
    exact nat f _
  detects := hit

theorem Operation.modEq {p n : ℕ} (op : Operation p n) (hp : p ≠ 0)
    {f : Self} {a b : ℤ} (ha : HasMultiplier f 3 a) (hb : HasMultiplier f n b) :
    a ≡ b [ZMOD (p : ℤ)] := by
  obtain ⟨x,y,_,hy,he⟩ := op.detects
  apply hy.congruent hp
  calc
    a • ρ p G n y = op.act (pull f 3 x) := by rw [ha.on_class, map_zsmul, he]
    _ = pullMod p f n (ρ p G n y) := by rw [op.natural, he]
    _ = ρ p G n (pull f n y) := (Cohomology.reduce_pull (singMap f) y).symm
    _ = b • ρ p G n y := by rw [hb.on_class, map_zsmul]

structure ParityOperations where
  squareHit : ∃ (x : H G 3) (y : H G 5), Generates x ∧ Generates y ∧
    Square.sq2 (Sing G) (ρ 2 G 3 x) = ρ 2 G 5 y
  secondary : Operation 2 7

def ParityOperations.sq2 (ops : ParityOperations) : Operation 2 5 :=
  Operation.ofPrimary (Square.sq2 (Sing G))
    (fun f => Square.natural (singMap f)) ops.squareHit

variable {f : Self} {t : Multi}

theorem HasMultidegree.parity (h : HasMultidegree f t) (ops : ParityOperations) :
    t.t3 ≡ t.t5 [ZMOD 2] ∧ t.t3 ≡ t.t7 [ZMOD 2] :=
  ⟨ops.sq2.modEq (by decide) h.1 h.2.1, ops.secondary.modEq (by decide) h.1 h.2.2⟩

theorem HasMultidegree.admissible (h : HasMultidegree f t) (ops : ParityOperations)
    (power : Operation 3 7) : t.admissible := by
  obtain ⟨h5,h7⟩ := h.parity ops
  have h3 : t.t3 ≡ t.t7 [ZMOD 3] := power.modEq (by decide) h.1 h.2.2
  refine ⟨h5, ?_⟩
  unfold Int.ModEq at h7 h3 ⊢
  omega

theorem HasDegree.allowed {d : ℤ} (hd : HasDegree f d) (u : Generators)
    (ops : ParityOperations) : Odd d ∨ 8 ∣ d := by
  obtain ⟨t,ht⟩ := u.exists_multidegree f
  rw [hd.unique (ht.degree u)]
  exact Multi.product_allowed_of_parity (ht.parity ops)

end SU4
