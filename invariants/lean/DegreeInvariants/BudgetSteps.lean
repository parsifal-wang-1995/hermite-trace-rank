module

public import DegreeInvariants.PriceDescent

/-!
# Safe steps with rounded readings

Given the chamber comparison of PriceDescent, the inverse price is
known within 2/m. We prove both stopping tests and that a rounded jump
cannot overshoot the hidden multiplicity. The argument is quantitative.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.PriceDescent
variable {m u v c w x a b d : ℝ}

/-- At a selected minimum measured inverse price, the other relative
prices differ from it on the high side by at most 36/m. -/
theorem nearby {z y : ℝ} (hm : 0 < m)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hx' : x ≤ 3) (hy' : y ≤ 3)
    (hf : 1/x ≤ v + 2/m)
    (hg : z - 2/m ≤ 1/y) (h : v ≤ z) : y ≤ x*(1+36/m) := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have h0 : 1/x - 1/y ≤ 4/m := by
    simp only [div_eq_mul_inv] at hf hg ⊢
    linarith
  field_simp at h0
  have h1 : x*y ≤ 9 := by nlinarith
  field_simp
  nlinarith

theorem stop (hm : 0 < m) (hx : 1 ≤ x) (hx' : x ≤ 3)
    (he : v - 2/m ≤ 1/x) (hs : 1 - 8/m ≤ v) :
    x ≤ 1+30/m := by
  have hp : 0 < x := by linarith
  have h : 1 - 10/m ≤ 1/x := by
    simp only [div_eq_mul_inv] at he hs ⊢
    linarith
  field_simp at h ⊢
  nlinarith

/-- b is the present supporting slope. a is the desired one and w*d=a.
After stepping down, d is still a lower bound on the number of copies. -/
theorem jump (hm : 32 ≤ m) (hw : 0 < w) (hx : 1 ≤ x)
    (hc : m/2 ≤ c) (ht : a = w*d) (hp : b*x^2 = w*c)
    (ha : a ≤ b) (he : 1/x ≤ v + 2/m) (hs : v < 1 - 8/m) :
    d ≤ c*(v+2/m)^2 ∧ c*(v+2/m)^2 ≤ c-1 := by
  have hm' : 0 < m := by linarith
  have hc' : 0 < c := by linarith
  have hx' : 0 < x := by linarith
  have hv : 0 < v+2/m := (one_div_pos.mpr hx').trans_le he
  constructor
  · have h₁ : d ≤ c*(1/x)^2 := by
      have h0 : w*d*x^2 ≤ w*c := hp ▸ (mul_le_mul_of_nonneg_right
        (ht ▸ ha : w*d ≤ b) (sq_nonneg x))
      field_simp
      exact le_of_mul_le_mul_left (by nlinarith : w*(d*x^2) ≤ w*c) hw
    apply h₁.trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (one_div_pos.mpr hx').le he 2) hc'.le
  · have h₁ : (v+2/m)^2 ≤ 1-6/m := by
      have h₂ : v+2/m ≤ 1-6/m := by
        simp only [div_eq_mul_inv] at hs ⊢
        linarith
      have h₃ : 0 < 6/m := by positivity
      nlinarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hc'.le
    have h₃ : c*(1-6/m) ≤ c-1 := by field_simp; linarith
    exact h₂.trans h₃

end DegreeInvariants.PriceDescent
