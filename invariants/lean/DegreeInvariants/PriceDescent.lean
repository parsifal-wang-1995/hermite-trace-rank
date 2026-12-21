module

public import DegreeInvariants.BranchPrices
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Monotone access to a linear region of a price function

All prices in this file are divided by the target prices. The charge
of one copy of label i is w i / x i at the relative price x i.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.PriceDescent
open Finset BranchPrices
variable {I : Type*} [Fintype I]
variable {M : (I → ℝ) → ℝ} {w c d x y a b : I → ℝ}

def Submod (M : (I → ℝ) → ℝ) : Prop :=
  ∀ p q, Pos p → Pos q → M (p ⊓ q) + M (p ⊔ q) ≤ M p + M q

def total (M : (I → ℝ) → ℝ) (w c x : I → ℝ) := M x + cost w c x

structure Minimum (M : (I → ℝ) → ℝ) (w c x : I → ℝ) : Prop where
  pos : Pos x
  least : ∀ y, Pos y → total M w c x ≤ total M w c y
  unique : ∀ y, Pos y → total M w c x = total M w c y → x = y

theorem monotone (hm : Submod M) (hw : Pos w) (h : c ≤ d)
    (hc : Minimum M w c x) (hd : Minimum M w d y) : x ≤ y := by
  have cmp : cost w c (x ⊓ y) + cost w d (x ⊔ y) ≤ cost w c x + cost w d y := by
    unfold cost
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [Pi.inf_apply,Pi.sup_apply]
    rcases le_total (x i) (y i) with he|he
    · rw [inf_eq_left.mpr he,sup_eq_right.mpr he]
    rw [inf_eq_right.mpr he,sup_eq_left.mpr he]
    have hx := hc.pos i
    have hy := hd.pos i
    have hc' := mul_le_mul_of_nonneg_left (h i) (hw i).le
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hc')]
  have hi : Pos (x ⊓ y) := fun i ↦ lt_min (hc.pos i) (hd.pos i)
  have hs : Pos (x ⊔ y) := fun i ↦ (hc.pos i).trans_le le_sup_left
  apply inf_eq_left.mp
  apply Eq.symm
  apply hc.unique _ hi
  have h0 := hc.least _ hi
  have h1 := hd.least _ hs
  unfold total at *
  linarith [hm _ _ hc.pos hd.pos]

variable [DecidableEq I]

/-- Difference of the objective after removing one step in one coordinate. -/
theorem drop (a x : I → ℝ) (i : I) (t : ℝ) :
    pair a (Function.update x i (x i - t)) = pair a x - a i*t := by
  unfold pair
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j ↦ a j*x j) (mem_univ i)]
  rw [Function.update_self]
  have hx : ∑ j ∈ univ.erase i, a j*Function.update x i (x i-t) j =
            ∑ j ∈ univ.erase i, a j*x j := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hx]
  ring

/-- Raising other prices can only decrease the slope in the given coordinate.
The slope at the raised price is also active one small step to the left. -/
theorem near_maximum (hm : Submod M) {i : I} {t : ℝ}
    (hb : Active M b x) (ha : Active M a y)
    (hxy : x ≤ y) (hi : x i = y i) (ht : 0 < t) (hp : t < y i)
    (hy : Active M a (Function.update y i (y i-t))) : a i ≤ b i := by
  let xl := Function.update x i (x i-t)
  let yl := Function.update y i (y i-t)
  have hi' : x ⊓ yl = xl := by
    ext j
    by_cases h : j = i
    · subst j
      simp [xl,yl,hi,inf_eq_right.mpr (sub_le_self _ ht.le)]
    simp [xl,yl,h,inf_eq_left.mpr (hxy j)]
  have hs : x ⊔ yl = y := by
    ext j
    by_cases h : j = i
    · subst j
      simp [yl,hi,sup_eq_left.mpr (sub_le_self _ ht.le)]
    simp [yl,h,sup_eq_right.mpr (hxy j)]
  have hpos : Pos xl := by
    intro j
    by_cases h : j = i
    · subst j
      simp [xl,hi,sub_pos.mpr hp]
    simpa only [xl,Function.update_of_ne h] using hb.price j
  have H := hm x yl hb.price hy.price
  rw [hi', hs, ← ha.value, ← hb.value, ← hy.value, drop] at H
  have H' := hb.support xl hpos
  unfold xl at H'
  rw [drop] at H'
  exact le_of_mul_le_mul_right (by linarith : a i*t ≤ b i*t) ht


theorem unit_cost (w c x : I → ℝ) (i : I) :
    cost w (Function.update c i (c i+1)) x = cost w c x + w i/x i := by
  unfold cost
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j ↦ w j*c j/x j) (mem_univ i)]
  rw [Function.update_self]
  have hx : ∑ j ∈ univ.erase i, w j*Function.update c i (c i+1) j/x j =
            ∑ j ∈ univ.erase i, w j*c j/x j := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hx]
  ring

/-- The secant is bounded by the two reciprocal prices, even at ties. -/
theorem secant (i : I) (hc : Minimum M w c x)
    (hd : Minimum M w (Function.update c i (c i+1)) y) :
    let gap := total M w (Function.update c i (c i+1)) y - total M w c x
    w i/y i ≤ gap ∧ gap ≤ w i/x i := by
  have h₁ := hc.least _ hd.pos
  have h₂ := hd.least _ hc.pos
  dsimp only
  unfold total at *
  rw [unit_cost,unit_cost] at h₂
  rw [unit_cost]
  constructor <;> linarith

end DegreeInvariants.PriceDescent
