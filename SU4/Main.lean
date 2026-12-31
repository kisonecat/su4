module

public import SU4.LoopTests

/-!
# The degree-seven parity obstruction and Corollary B

The mod-two class Sq²(y) on ΩSU(4) is nonzero by the product test.
Pullbacks along β and its pointwise inverse distinguish u³ and u y
modulo that class. If a family g on CP³ pulls u back to zero and
w back to a nonzero class modulo two, w gives
a fourth independent class. This contradicts the bound of eight elements
in H⁶. For a general self-map f, first multiply f by the power map
of exponent −t₃ and apply the obstruction to its action on β.

The two congruences force the three multipliers to be all odd or all even.
The converse uses the explicit witnesses in SU4.Conjugation.
-/

@[expose] public section
noncomputable section
namespace SU4.Loops
open Rotation

def extend {A M : Type} [AddCommGroup M] (a : M) (f : A → M) (p : Bool × A) : M :=
  (if p.1 then a else 0) + f p.2

theorem extend_injective {A M N : Type} [AddCommGroup M] [AddCommGroup N]
    {a : M} {f : A → M} (hf : Function.Injective f) (p : M →+ N)
    (ha : p a ≠ 0) (hp : ∀ x, p (f x) = 0) :
    Function.Injective (extend a f) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ he
  have hh := congrArg p he
  cases b <;> cases c <;> simp [extend,hp,ha,Ne.symm ha] at hh he ⊢ <;> exact hf he

/-- Four successive nonzero tests would embed the 16 binary combinations
of four classes into a group of at most eight elements. -/
theorem too_many {N : Type} [AddCommGroup N] (p q r : Six →+ N) (d x t z : Six)
    (hd : d ≠ 0) (pd : p d = 0) (px : p x ≠ 0)
    (qd : q d = 0) (qx : q x = 0) (qt : q t ≠ 0)
    (rd : r d = 0) (rx : r x = 0) (rt : r t = 0) (rz : r z ≠ 0) : False := by
  let a : Bool → Six := fun b => if b then d else 0
  have ha : Function.Injective a := by
    intro b c e
    cases b <;> cases c <;> simp [a,hd,Ne.symm hd] at e ⊢
  have hb : Function.Injective (extend x a) :=
    extend_injective ha p px (by intro b; cases b <;> simp [a,pd])
  have hc : Function.Injective (extend t (extend x a)) :=
    extend_injective hb q qt (by
      rintro ⟨b,c⟩
      cases b <;> cases c <;> simp [a,extend,qx,qd])
  have he : Function.Injective (extend z (extend t (extend x a))) :=
    extend_injective hc r rz (by
      rintro ⟨b,c,e⟩
      cases b <;> cases c <;> cases e <;> simp [a,extend,rd,rx,rt])
  have h := (Nat.card_le_card_of_injective _ he).trans card_six
  simp at h

abbrev probe (g : C(P,Ω)) : Six →+ Hmod 2 P 6 := Cohomology.pull K (singMap g) 6

theorem probe_red (g : C(P,Ω)) (x : H Ω 6) :
    probe g (ρ 2 Ω 6 x) = ρ 2 P 6 (pull g 6 x) := (Cohomology.reduce_pull _ _).symm

theorem probe_sq (g : C(P,Ω)) (y : H Ω 4) : probe g (sq Ω y) = 0 :=
  (sq_natural g y).trans (sq_P _)

theorem act_pull {m : ℕ} {f : Self} {k : ℤ} (hf : HasMultiplier f (m+1) k)
    (h : DetectedOnAxes (m+1)) (hm : Even m) (x : H G (m+1)) :
    pull ((act f).comp β) m (σ m x) = k • pull β m (σ m x) := by
  rw [pull_comp,act_σ h hm,hf.on_class,map_zsmul,map_zsmul]

def inverse : Self := (ContinuousMap.id G)^(-1 : ℤ)
abbrev rev := (act inverse).comp β

theorem rev_u : pull rev 2 u = - B := by
  have h := (generators.identity.zpow axisTests (-1)).1
  simpa [rev,inverse,B,u,v] using! act_pull (m:=2) h axisTests.three (by decide) generators.x3

theorem rev_v : pull rev 4 v = - pull β 4 v := by
  have h := (generators.identity.zpow axisTests (-1)).2.1
  simpa [rev,inverse,B,u,v] using! act_pull (m:=4) h axisTests.five (by decide) generators.x5

theorem square_neg (a : H P 2) : square (-a) = square a := by
  simpa [square] using Cohomology.cup_zsmul a a (-1) (-1)

theorem rev_y {y : H Ω 4} (hy : square u - v = (2 : ℤ) • y) :
    pull rev 4 y = square B - pull β 4 y := by
  apply twice_inj
  rw [zsmul_sub,← map_zsmul,← map_zsmul,← hy,map_sub,map_sub,square_pull,square_pull,
    rev_u,rev_v,square_neg]
  unfold B
  abel

def pair {Y : Type} [TopologicalSpace Y] (a : H Y 2) (b : H Y 4) : H Y 6 :=
  Cohomology.cup (p := 2) (q := 4) a b

theorem cube_eq {Y : Type} [TopologicalSpace Y] (a : H Y 2) :
    cube a = pair a (square a) := Products.assoc a a a

theorem pull_pair (g : C(P,Ω)) (x : H Ω 2) (y : H Ω 4) :
    pull g 6 (pair x y) = pair (pull g 2 x) (pull g 4 y) := Products.pullCup _ _ _

theorem neg_pair (a : H P 2) (b : H P 4) : pair (-a) b = -pair a b := by
  simpa [pair] using Cohomology.cup_zsmul a b (-1) 1

theorem pull_cube (g : C(P,Ω)) : pull g 6 (cube u) = cube (pull g 2 u) := by
  rw [cube_eq,pull_pair,square_pull,cube_eq]

theorem p_cube : probe β (ρ 2 Ω 6 (cube u)) ≠ 0 := by
  rw [probe_red,pull_cube]
  exact β_cube_ne

theorem q_cube : (probe β + probe rev) (ρ 2 Ω 6 (cube u)) = 0 := by
  rw [AddMonoidHom.add_apply,probe_red,probe_red,pull_cube,pull_cube,rev_u,
    cube_eq,cube_eq,square_neg,neg_pair,mod_neg]
  exact mod_plus _

theorem q_pair {y : H Ω 4} (hy : square u - v = (2 : ℤ) • y) :
    (probe β + probe rev) (ρ 2 Ω 6 (pair u y)) ≠ 0 := by
  rw [AddMonoidHom.add_apply,probe_red,probe_red,pull_pair,pull_pair,rev_u,rev_y hy,
    neg_pair,mod_neg,← map_add]
  change ρ 2 P 6 (pair B _ + pair B _) ≠ 0
  unfold pair
  rw [← Products.cup_add,add_sub_cancel]
  rw [← show cube B = Cohomology.cup B (square B) from cube_eq _]
  exact β_cube_ne

theorem zero_pair (a : H P 4) : pair 0 a = 0 := by
  simpa [pair] using Cohomology.cup_zsmul B a 0 1

theorem odd_w {k : ℤ} (hk : Odd k) :
    ρ 2 P 6 (k • pull β 6 w) ≠ 0 := by
  obtain ⟨i,rfl⟩ := hk
  rw [add_zsmul,one_zsmul,map_add,mul_smul,mod_twice,zero_add]
  exact β_w_ne

/-- No based loop family over CP³ can kill u integrally and detect w modulo two. -/
theorem obstruction (g : C(P,Ω)) (hg : pull g 2 u = 0) :
    ρ 2 P 6 (pull g 6 w) = 0 := by
  by_contra hz
  obtain ⟨y,hy⟩ := half_exists
  apply too_many (probe β) (probe β + probe rev) (probe g)
    (sq Ω y) (ρ 2 Ω 6 (cube u)) (ρ 2 Ω 6 (pair u y)) (ρ 2 Ω 6 w)
    (sq_half_ne hy) (probe_sq _ _) p_cube _ q_cube (q_pair hy) (probe_sq _ _)
  · rw [probe_red,cube_eq,pull_pair,hg,zero_pair,map_zero]
  · rw [probe_red,pull_pair,hg,zero_pair,map_zero]
  · rw [probe_red]
    exact hz
  · rw [AddMonoidHom.add_apply,probe_sq,probe_sq,add_zero]

theorem even_seven {f : Self} {k : ℤ} (h3 : HasMultiplier f 3 0)
    (h7 : HasMultiplier f 7 k) : Even k := by
  rcases Int.even_or_odd k with he|ho
  · exact he
  exfalso
  let g := (act f).comp β
  have e : pull g 2 u = 0 :=
    (act_pull (m:=2) h3 axisTests.three (by decide) generators.x3).trans (zero_smul _ _)
  have h : pull g 6 w = k • pull β 6 w :=
    act_pull (m:=6) h7 axisTests.seven (by decide) generators.x7
  exact odd_w ho (h ▸ obstruction g e)

end SU4.Loops

namespace SU4

theorem HasMultidegree.parity37 {f : Self} {t : Multi} (h : HasMultidegree f t) :
    t.t3 ≡ t.t7 [ZMOD 2] := by
  have hc := h.mul axisTests (generators.identity.zpow axisTests (-t.t3))
  have h3 : HasMultiplier (f * (ContinuousMap.id G)^(-t.t3)) 3 0 := by
    simpa using hc.1
  have h7 : HasMultiplier (f * (ContinuousMap.id G)^(-t.t3)) 7 (t.t7 - t.t3) := by
    simpa [sub_eq_add_neg] using hc.2.2
  obtain ⟨i,hi⟩ := Loops.even_seven h3 h7
  exact Int.modEq_iff_dvd.mpr ⟨i,hi.trans (two_mul i).symm⟩

theorem necessity {d : ℤ} (hd : d ∈ degrees) : Odd d ∨ 8 ∣ d := by
  obtain ⟨f,hf⟩ := hd
  obtain ⟨t,ht⟩ := generators.exists_multidegree f
  rw [hf.unique (ht.degree generators)]
  exact Multi.product_allowed_of_parity ⟨ht.parity35,ht.parity37⟩

/-- Fowler–Kennedy, Corollary B. The ordinary degrees of continuous self-maps
of SU(4) are precisely the odd integers and the multiples of eight. -/
theorem main : CorollaryB := fun _ => ⟨necessity,realization⟩

end SU4
