module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring

/-! The integer part of Fowler–Kennedy, Theorem A and Corollary B. -/
@[expose] public section
namespace SU4

@[ext]
structure Multi where
  t3 : ℤ
  t5 : ℤ
  t7 : ℤ
  deriving DecidableEq, Repr

namespace Multi

def admissible (t : Multi) : Prop :=
  t.t3 ≡ t.t5 [ZMOD 2] ∧ t.t3 ≡ t.t7 [ZMOD 6]

def product (t : Multi) : ℤ := t.t3 * t.t5 * t.t7

/-- Coefficients of the identity, conjugation and the map through the 7-sphere. -/
def combination (i j k : ℤ) : Multi := ⟨i + j, i - j, i + j + 6 * k⟩

theorem admissible_iff_combination (t : Multi) :
    t.admissible ↔ ∃ i j k, combination i j k = t := by
  rcases t with ⟨a,b,c⟩
  simp only [admissible, Int.ModEq, combination, Multi.mk.injEq]
  constructor
  · rintro ⟨hab,hac⟩
    exact ⟨(a + b) / 2, (a - b) / 2, (c - a) / 6, by omega⟩
  · rintro ⟨i,j,k,rfl,rfl,rfl⟩
    omega

theorem product_allowed_of_parity {t : Multi}
    (h : t.t3 ≡ t.t5 [ZMOD 2] ∧ t.t3 ≡ t.t7 [ZMOD 2]) :
    Odd t.product ∨ 8 ∣ t.product := by
  rcases t with ⟨a,b,c⟩
  simp only [Int.ModEq] at h
  change Odd (a * b * c) ∨ 8 ∣ a * b * c
  by_cases ha : a % 2 = 1
  · have oa : Odd a := ⟨a / 2, by omega⟩
    have ob : Odd b := ⟨b / 2, by omega⟩
    have oc : Odd c := ⟨c / 2, by omega⟩
    exact Or.inl ((oa.mul ob).mul oc)
  · have ea : 2 ∣ a := by omega
    have eb : 2 ∣ b := by omega
    have ec : 2 ∣ c := by omega
    exact Or.inr (show 2 * 2 * 2 ∣ a * b * c from mul_dvd_mul (mul_dvd_mul ea eb) ec)

theorem admissible.product_allowed {t : Multi} (h : t.admissible) :
    Odd t.product ∨ 8 ∣ t.product :=
  product_allowed_of_parity ⟨h.1,h.2.of_dvd (by decide : (2 : ℤ) ∣ 6)⟩

/-- Coefficients i,j giving (1,d,1) for odd d and (2,2n,2) for d = 8n. -/
def exponents (d : ℤ) : ℤ × ℤ :=
  if d % 2 = 1 then ((d+1)/2, (1-d)/2) else (1+d/8, 1-d/8)

theorem exponents_product {d : ℤ} (h : Odd d ∨ 8 ∣ d) :
    (combination (exponents d).1 (exponents d).2 0).product = d := by
  rcases h with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · have e : exponents (2*n+1) = (n+1, -n) := by
      unfold exponents
      split <;> simp only [Prod.mk.injEq] <;> omega
    rw [e]
    dsimp [combination, product]
    ring
  · have e : exponents (8*n) = (1+n,1-n) := by
      unfold exponents
      split <;> simp only [Prod.mk.injEq] <;> omega
    rw [e]
    dsimp [combination, product]
    ring

theorem exists_product_iff (d : ℤ) :
    (∃ t : Multi, t.admissible ∧ t.product = d) ↔ Odd d ∨ 8 ∣ d := by
  constructor
  · rintro ⟨t,h,rfl⟩
    exact h.product_allowed
  · intro h
    exact ⟨_,(admissible_iff_combination _).mpr ⟨_,_,_,rfl⟩, exponents_product h⟩

end Multi
end SU4
