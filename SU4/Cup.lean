module

public import SU4.Cochains

/-! The Alexander–Whitney formula, with its coboundary, pullback and scalar laws. -/
@[expose] public section
noncomputable section
open CategoryTheory
open scoped Simplicial

namespace SU4.Cohomology
variable {X Y : SSet.{0}} {n p q : ℕ}

/-- The consecutive vertices from s to s + p, inclusive. -/
def interval (s p : ℕ) (h : s + p ≤ n) : ⦋p⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨s + i.val, by omega⟩,
    fun _ _ h => Nat.add_le_add_left h s⟩

def cut (s p : ℕ) (x : X _⦋n⦌) (h : s + p ≤ n) : X _⦋p⦌ :=
  X.map (interval s p h).op x

private theorem cut_inside (s p : ℕ) (x : X _⦋n+1⦌) (h : s+p ≤ n)
    (i : Fin (n+2)) (j : Fin (p+2)) (e : i.val = s+j.val) :
    cut s p (X.δ i x) h = X.δ j (cut s (p+1) x (by omega)) := by
  have eq : interval s p h ≫ SimplexCategory.δ i =
      SimplexCategory.δ j ≫ interval s (p+1) (n := n+1) (by omega) := by
    apply SimplexCategory.Hom.ext
    ext k
    have hk : k.val < p+1 := k.isLt
    change (i.succAbove ⟨s+k.val, by omega⟩).val = s + (j.succAbove k).val
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp <;> omega
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, eq]

private theorem cut_before (s p : ℕ) (x : X _⦋n+1⦌) (h : s+p ≤ n)
    (i : Fin (n+2)) (hi : i.val ≤ s) :
    cut s p (X.δ i x) h = cut (s+1) p x (by omega) := by
  have eq : interval s p h ≫ SimplexCategory.δ i =
      interval (s+1) p (n := n+1) (by omega) := by
    apply SimplexCategory.Hom.ext
    ext k
    have hk : k.val < p+1 := k.isLt
    change (i.succAbove ⟨s+k.val, by omega⟩).val = s + 1 + k.val
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split <;> simp <;> omega
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, eq]

private theorem cut_after (s p : ℕ) (x : X _⦋n+1⦌) (h : s+p ≤ n)
    (i : Fin (n+2)) (hi : s+p < i.val) :
    cut s p (X.δ i x) h = cut s p x (by omega) := by
  have eq : interval s p h ≫ SimplexCategory.δ i =
      interval s p (n := n+1) (by omega) := by
    apply SimplexCategory.Hom.ext
    ext k
    have hk : k.val < p+1 := k.isLt
    change (i.succAbove ⟨s+k.val, by omega⟩).val = s + k.val
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split <;> simp
    omega
  unfold cut SimplicialObject.δ
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, eq]

private theorem split_sum {a b : ℕ} (h : n = a+b) (f : Fin n → ℤ) :
    ∑ i, f i = (∑ i : Fin a, f ⟨i.val,by omega⟩) +
      ∑ i : Fin b, f ⟨a+i.val,by omega⟩ := by
  subst n
  exact Fin.sum_univ_add f

def cupAt (a : Cochain ℤ X p) (b : Cochain ℤ X q) (h : p + q = n) : Cochain ℤ X n :=
  fun x => a (cut 0 p x (by omega)) * b (cut p q x (by omega))

theorem d_cupAt (a : Cochain ℤ X p) (b : Cochain ℤ X q) (h : p+q = n) :
    d ℤ X n (cupAt a b h) = cupAt (d ℤ X p a) b (n := n+1) (by omega) +
      (-1 : ℤ)^p • cupAt a (d ℤ X q b) (by omega) := by
  funext x
  have left : X.δ (Fin.last (p+1)) (cut 0 (p+1) x (by omega)) =
      cut 0 p x (by omega) := by
    rw [← cut_inside 0 p x (by omega) ⟨p+1,by omega⟩ _ (by simp)]
    exact cut_after _ _ _ _ _ (by simp)
  have right : X.δ (0 : Fin (q+2)) (cut p (q+1) x (by omega)) =
      cut (p+1) q x (by omega) := by
    rw [← cut_inside p q x (by omega) ⟨p,by omega⟩ _ (by simp)]
    exact cut_before _ _ _ _ _ le_rfl
  rw [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  simp only [cupAt, d_apply]
  rw [split_sum (a := p+1) (b := q+1) (by omega),
      Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := q+1)]
  simp only [left, right, Fin.val_last, Fin.val_zero, pow_zero, one_mul, add_mul,
    mul_add, Finset.sum_mul, Finset.mul_sum]
  have cancel : (-1 : ℤ)^(p+1) * a (cut 0 p x (by omega)) * b (cut (p+1) q x (by omega)) +
      (-1 : ℤ)^p * (a (cut 0 p x (by omega)) * b (cut (p+1) q x (by omega))) = 0 := by
    ring
  rw [← add_assoc (_ : ℤ), add_assoc _ (_ * _ * _ : ℤ) (_ * (_ * _) : ℤ), cancel, add_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [cut_before p q _ _ _ (by simp; omega),
      cut_inside 0 p _ _ _ i.castSucc (by simp)]
    simp [mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    rw [cut_after 0 p _ _ _ (by simp; omega),
      cut_inside p q _ _ _ i.succ (by simp; omega)]
    simp only [Fin.val_succ, pow_add, pow_one]
    ring

@[simp] theorem cupAt_zero (a : Cochain ℤ X p) (h : p+q = n) :
    cupAt a (0 : Cochain ℤ X q) h = 0 := by ext; simp [cupAt]

@[simp] theorem zero_cupAt (b : Cochain ℤ X q) (h : p+q = n) :
    cupAt (0 : Cochain ℤ X p) b h = 0 := by ext; simp [cupAt]

def cupCycle (a : Cycles ℤ X p) (b : Cycles ℤ X q) : Cycles ℤ X (p+q) :=
  ⟨cupAt a.val b.val rfl, by
    change d ℤ X _ _ = 0
    rw [d_cupAt, show d ℤ X p a.val = 0 from a.property, show d ℤ X q b.val = 0 from b.property]
    simp⟩

private theorem boundary_cup (c : Cochain ℤ X p) (b : Cycles ℤ X q) (h : p+1+q = n) :
    (⟨cupAt (d ℤ X p c) b.val h, by
      change d ℤ X _ _ = 0
      rw [d_cupAt, d_d, show d ℤ X q b.val = 0 from b.property]
      simp⟩ : Cycles ℤ X n) ∈ boundaries ℤ X n := by
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨cupAt c b.val (n := m) (by omega), Subtype.ext ?_⟩
    change d ℤ X _ (cupAt c b.val _) = cupAt (d ℤ X p c) b.val h
    rw [d_cupAt, show d ℤ X q b.val = 0 from b.property, cupAt_zero, smul_zero, add_zero]

private theorem boundary_left (a : Cycles ℤ X p) (b : Cycles ℤ X q)
    (ha : a ∈ boundaries ℤ X p) : cupCycle a b ∈ boundaries ℤ X (p+q) := by
  cases p with
  | zero =>
    have e : a = 0 := ha
    rw [e, show cupCycle (0 : Cycles ℤ X 0) b = 0 from Subtype.ext (zero_cupAt b.val rfl)]
    exact zero_mem _
  | succ p =>
    obtain ⟨c,rfl⟩ := ha
    exact boundary_cup c b rfl

private theorem boundary_right (a : Cycles ℤ X p) (b : Cycles ℤ X q)
    (hb : b ∈ boundaries ℤ X q) : cupCycle a b ∈ boundaries ℤ X (p+q) := by
  cases q with
  | zero =>
    have e : b = 0 := hb
    rw [e, show cupCycle a (0 : Cycles ℤ X 0) = 0 from Subtype.ext (cupAt_zero a.val rfl)]
    exact zero_mem _
  | succ q =>
    obtain ⟨c,rfl⟩ := hb
    refine ⟨(-1 : ℤ)^p • cupAt a.val c rfl, Subtype.ext ?_⟩
    change d ℤ X _ _ = _
    rw [map_zsmul, d_cupAt, show d ℤ X p a.val = 0 from a.property,
        zero_cupAt, zero_add, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
    rfl

theorem cup_congr (a a' : Cycles ℤ X p) (b b' : Cycles ℤ X q)
    (ha : ofCycle ℤ X p a = ofCycle ℤ X p a') (hb : ofCycle ℤ X q b = ofCycle ℤ X q b') :
    ofCycle ℤ X _ (cupCycle a b) = ofCycle ℤ X _ (cupCycle a' b') := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have eq : cupCycle a b - cupCycle a' b' = cupCycle (a-a') b + cupCycle a' (b-b') := by
    apply Subtype.ext
    funext x
    simp [cupCycle, cupAt]
    ring
  rw [eq]
  exact add_mem (boundary_left _ _ (QuotientAddGroup.eq_iff_sub_mem.mp ha))
    (boundary_right _ _ (QuotientAddGroup.eq_iff_sub_mem.mp hb))

/-- Integral cup product via front and back faces with one vertex in common. -/
def cup (a : H ℤ X p) (b : H ℤ X q) : H ℤ X (p+q) :=
  Quotient.liftOn₂' a b (fun c e => ofCycle ℤ X _ (cupCycle c e))
    fun c e c' e' hc he => cup_congr c c' e e' (Quotient.sound' hc) (Quotient.sound' he)

theorem cup_ofCycle (a : Cycles ℤ X p) (b : Cycles ℤ X q) :
    cup (ofCycle ℤ X p a) (ofCycle ℤ X q b) = ofCycle ℤ X _ (cupCycle a b) := rfl

theorem cup_zsmul (a : H ℤ X p) (b : H ℤ X q) (i j : ℤ) :
    cup (i • a) (j • b) = (i*j) • cup a b := by
  obtain ⟨c,rfl⟩ := exists_cycle a
  obtain ⟨e,rfl⟩ := exists_cycle b
  rw [← map_zsmul, ← map_zsmul, cup_ofCycle, cup_ofCycle, ← map_zsmul]
  congr 1
  apply Subtype.ext
  funext x
  simp [cupCycle, cupAt, zsmul_eq_mul]
  ring

theorem pull_cup (f : X ⟶ Y) (a : H ℤ Y p) (b : H ℤ Y q) :
    pull ℤ f _ (cup a b) = cup (pull ℤ f _ a) (pull ℤ f _ b) := by
  obtain ⟨c,rfl⟩ := exists_cycle a
  obtain ⟨e,rfl⟩ := exists_cycle b
  rw [cup_ofCycle, pull_ofCycle, pull_ofCycle, pull_ofCycle, cup_ofCycle]
  congr 1
  apply Subtype.ext
  funext x
  simp [pullCycle, pre, cupCycle, cupAt, cut, NatTrans.naturality_apply]

end SU4.Cohomology
