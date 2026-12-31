module

public import SU4.Degree

/-!
In degrees 3, 5, 7 the Künneth calculation has no mixed term. Only injectivity
of restriction to the two axes is used below. It implies primitivity, and hence
additivity under pointwise multiplication of continuous maps.
-/
@[expose] public section
noncomputable section
namespace SU4

def axisL : C(G,G × G) := (ContinuousMap.id G).prodMk (ContinuousMap.const G 1)
def axisR : C(G,G × G) := (ContinuousMap.const G 1).prodMk (ContinuousMap.id G)
def multiply : C(G × G,G) := ContinuousMap.fst * ContinuousMap.snd

def DetectedOnAxes (n : ℕ) : Prop :=
  Function.Injective fun x : H (G × G) n => (pull axisL n x, pull axisR n x)

structure AxisTests : Prop where
  three : DetectedOnAxes 3
  five : DetectedOnAxes 5
  seven : DetectedOnAxes 7

variable {n : ℕ}

theorem DetectedOnAxes.primitive (h : DetectedOnAxes n) (hn : Odd n) (x : H G n) :
    pull multiply n x = pull ContinuousMap.fst n x + pull ContinuousMap.snd n x := by
  apply h
  apply Prod.ext
  · change pull axisL n _ = pull axisL n _
    have e : multiply.comp axisL = ContinuousMap.id G := ContinuousMap.ext fun g => mul_one g
    have e₁ : (ContinuousMap.fst : C(G × G,G)).comp axisL = ContinuousMap.id G := rfl
    have e₂ : (ContinuousMap.snd : C(G × G,G)).comp axisL = ContinuousMap.const G 1 := rfl
    rw [map_add, ← pull_comp, ← pull_comp, ← pull_comp, e, e₁, e₂, pull_const_odd hn, add_zero]
  · change pull axisR n _ = pull axisR n _
    have e : multiply.comp axisR = ContinuousMap.id G := ContinuousMap.ext fun g => one_mul g
    have e₁ : (ContinuousMap.fst : C(G × G,G)).comp axisR = ContinuousMap.const G 1 := rfl
    have e₂ : (ContinuousMap.snd : C(G × G,G)).comp axisR = ContinuousMap.id G := rfl
    rw [map_add, ← pull_comp, ← pull_comp, ← pull_comp, e, e₁, e₂, pull_const_odd hn, zero_add]

theorem DetectedOnAxes.pull_mul (h : DetectedOnAxes n) (hn : Odd n) (f g : Self) (x : H G n) :
    pull (f*g) n x = pull f n x + pull g n x := by
  change pull (multiply.comp (f.prodMk g)) n x = _
  rw [pull_comp, h.primitive hn, map_add, ← pull_comp, ← pull_comp]
  rfl

theorem DetectedOnAxes.pull_zpow (h : DetectedOnAxes n) (hn : Odd n) (f : Self)
    (k : ℤ) (x : H G n) : pull (f^k) n x = k • pull f n x := by
  have unit : pull (1 : Self) n x = 0 := pull_const_odd hn (1 : G) x
  have inv : pull f⁻¹ n x = - pull f n x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← h.pull_mul hn, inv_mul_cancel, unit]
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, unit, zero_smul]
  | succ i ih => rw [zpow_add_one, h.pull_mul hn, ih, add_zsmul, one_smul]
  | pred i ih => rw [zpow_sub_one, h.pull_mul hn, ih, inv, sub_smul, one_smul, sub_eq_add_neg]

variable {f g : Self} {a b : ℤ} {s t : Multi}

theorem HasMultiplier.mul (h : DetectedOnAxes n) (hn : Odd n)
    (hf : HasMultiplier f n a) (hg : HasMultiplier g n b) :
    HasMultiplier (f*g) n (a+b) := by
  obtain ⟨x,hx,he⟩ := hf
  exact ⟨x,hx,by rw [h.pull_mul hn, he, hg.on_class, add_zsmul]⟩

theorem HasMultiplier.zpow (h : DetectedOnAxes n) (hn : Odd n) (hf : HasMultiplier f n a)
    (i : ℤ) : HasMultiplier (f^i) n (i*a) := by
  obtain ⟨x,hx,he⟩ := hf
  exact ⟨x,hx,by rw [h.pull_zpow hn, he, mul_smul]⟩

theorem HasMultidegree.mul (h : AxisTests) (hf : HasMultidegree f s) (hg : HasMultidegree g t) :
    HasMultidegree (f*g) ⟨s.t3+t.t3, s.t5+t.t5, s.t7+t.t7⟩ :=
  ⟨hf.1.mul h.three (by decide) hg.1, hf.2.1.mul h.five (by decide) hg.2.1,
    hf.2.2.mul h.seven (by decide) hg.2.2⟩

theorem HasMultidegree.zpow (h : AxisTests) (hf : HasMultidegree f t) (i : ℤ) :
    HasMultidegree (f^i) ⟨i*t.t3, i*t.t5, i*t.t7⟩ :=
  ⟨hf.1.zpow h.three (by decide) i, hf.2.1.zpow h.five (by decide) i,
    hf.2.2.zpow h.seven (by decide) i⟩

theorem Generators.identity (u : Generators) :
    HasMultidegree (ContinuousMap.id G) ⟨1,1,1⟩ :=
  ⟨u.gen3.identity, u.gen5.identity, u.gen7.identity⟩

/-- Section 5, for every integer exponent. -/
theorem degree_power (u : Generators) (h : AxisTests) (k : ℤ) :
    HasDegree ((ContinuousMap.id G)^k) (k^3) := by
  have e := (u.identity.zpow h k).degree u
  simpa [Multi.product, pow_succ] using e

end SU4
