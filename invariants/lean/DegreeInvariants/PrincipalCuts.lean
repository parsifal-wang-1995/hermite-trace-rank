module

public import DegreeInvariants.GridOptimum

/-!
# The principal partition on a finite product of chains

The intercept is submodular and the penalty strictly decreases.
The proof includes restriction of a split to its two endpoints.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Finset

variable {J : Type} {K : ℤ} {x y z : J → ℤ}

theorem low_allowed (hx : allowed K x) (hy : allowed K y) : allowed K (x ⊓ y) := by
  intro i
  exact mem_Icc.mpr ⟨le_inf (mem_Icc.mp (hx i)).1 (mem_Icc.mp (hy i)).1,
    inf_le_of_left_le (mem_Icc.mp (hx i)).2⟩

theorem high_allowed (hx : allowed K x) (hy : allowed K y) : allowed K (x ⊔ y) := by
  intro i
  exact mem_Icc.mpr ⟨le_sup_of_le_left (mem_Icc.mp (hx i)).1,
    sup_le (mem_Icc.mp (hx i)).2 (mem_Icc.mp (hy i)).2⟩

structure Family (J : Type) where
  mass : (J → ℤ) → ℝ
  charge : (J → ℤ) → ℝ
  strict : StrictAnti charge
  sub : ∀ x y, mass (x ⊓ y) + mass (x ⊔ y) ≤ mass x + mass y
  modular : ∀ x y, charge (x ⊓ y) + charge (x ⊔ y) = charge x + charge y

namespace Family
variable (f : Family J) {a b t : ℝ}

def eval (a : ℝ) (x : J → ℤ) := f.mass x + a * f.charge x
def slope (x y : J → ℤ) := (f.mass y - f.mass x) / (f.charge x - f.charge y)

structure Best (K : ℤ) (a : ℝ) (x : J → ℤ) : Prop where
  valid : allowed K x
  opt : ∀ z, allowed K z → f.eval a x ≤ f.eval a z

theorem uncross (x y : J → ℤ) (a : ℝ) :
    f.eval a (x ⊓ y) + f.eval a (x ⊔ y) ≤ f.eval a x + f.eval a y := by
  unfold eval
  linarith only [f.sub x y,congrArg (a * ·) (f.modular x y)]

theorem order (ha : f.Best K a x) (hb : f.Best K b y) (h : a < b) :
    x ≤ y := by
  by_contra hn
  have strict := f.strict (right_lt_sup.mpr hn)
  have l := ha.opt _ (low_allowed ha.valid hb.valid)
  have r := hb.opt _ (high_allowed ha.valid hb.valid)
  have u := f.uncross x y a
  unfold eval at l r u
  nlinarith only [l,r,u,mul_pos (sub_pos.mpr h) (sub_pos.mpr strict)]

theorem slope_tie (hxy : x < y) :
    f.eval (f.slope x y) x = f.eval (f.slope x y) y := by
  have he : f.slope x y * (f.charge x - f.charge y) = f.mass y - f.mass x :=
    div_mul_cancel₀ _ (sub_pos.mpr (f.strict hxy)).ne'
  unfold eval
  linarith only [he]

theorem between (ha : f.Best K a x) (hb : f.Best K b y) (hxy : x < y) :
    a ≤ f.slope x y ∧ f.slope x y ≤ b := by
  have h := sub_pos.mpr (f.strict hxy)
  have h1 := ha.opt _ hb.valid
  have h2 := hb.opt _ ha.valid
  rw [slope,le_div_iff₀ h,div_le_iff₀ h]
  unfold eval at h1 h2
  constructor <;> linarith

theorem trim_low (ha : f.Best K a x) (hz : allowed K z) (hat : a ≤ t) :
    f.eval t (x ⊔ z) ≤ f.eval t z := by
  have hs := mul_nonneg (sub_nonneg.mpr hat)
    (sub_nonneg.mpr (f.strict.antitone (le_sup_right (a := x) (b := z))))
  have h1 := ha.opt _ (low_allowed ha.valid hz)
  have h2 := f.uncross x z a
  unfold eval at *
  linarith

theorem trim_high (hb : f.Best K b y) (hz : allowed K z) (htb : t ≤ b) :
    f.eval t (z ⊓ y) ≤ f.eval t z := by
  have hs := mul_nonneg (sub_nonneg.mpr htb)
    (sub_nonneg.mpr (f.strict.antitone (inf_le_left (a := z) (b := y))))
  have h1 := hb.opt _ (high_allowed hz hb.valid)
  have h2 := f.uncross z y b
  unfold eval at *
  linarith

theorem split (ha : f.Best K a x) (hb : f.Best K b y) (hxy : x < y)
    {w : J → ℤ} (hw : allowed K w)
    (localMin : ∀ z, x ≤ z → z ≤ y → f.eval (f.slope x y) w ≤ f.eval (f.slope x y) z) :
    f.Best K (f.slope x y) w := by
  obtain ⟨ht,hs⟩ := f.between ha hb hxy
  refine ⟨hw,?_⟩
  intro v hv
  have cmp := (f.trim_high hb (high_allowed ha.valid hv) hs).trans (f.trim_low ha hv ht)
  exact (localMin _ (le_inf le_sup_left hxy.le) inf_le_right).trans cmp

/-- A leaf where no strict improvement is possible gives two
global minimizers at the measured ratio of increments. -/
theorem leaf (ha : f.Best K a x) (hb : f.Best K b y) (hxy : x < y)
    (none : ∀ z, x ≤ z → z ≤ y → f.eval (f.slope x y) x ≤ f.eval (f.slope x y) z) :
    f.Best K (f.slope x y) x ∧ f.Best K (f.slope x y) y := by
  have hl := f.split ha hb hxy ha.valid none
  exact ⟨hl,hb.valid,fun z hz ↦ (f.slope_tie hxy).symm.le.trans (hl.opt z hz)⟩

/-- If central membership switches at t, any pair of optimizers
straddling this level must occur at t. Equality at the switch
uses the least optimizer. -/
theorem jump {i : J} (ht : 0 < t)
    (test : ∀ a, 0 < a → ∃ k, LeastLevel K (f.eval a) k ∧ (1 ≤ k i ↔ t < a))
    (l : f.Best K a x) (r : f.Best K a y) (hx : x i < 1) (hy : 1 ≤ y i) : a = t := by
  rcases lt_trichotomy a t with h|h|h
  · obtain ⟨k,hk,e⟩ := test t ht
    have cmp := f.order r ⟨hk.valid,hk.best⟩ h
    exact (lt_irrefl _ (e.mp (hy.trans (cmp i)))).elim
  · exact h
  obtain ⟨k,hk,e⟩ := test a (ht.trans h)
  have cmp := hk.least _ l.valid (l.opt _ hk.valid)
  exact (hx.not_ge ((e.mpr h).trans (cmp i))).elim

end Family
end DegreeInvariants.Grid
