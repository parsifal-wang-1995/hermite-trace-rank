module

public import DegreeInvariants.PriceGrid

/-!
# Rounding a scalar minimizer at the midpoint

The coefficient c is a coordinate of a supporting vector of the
matrix cost. The charge is A/y. The two inequalities are exactly
the one-sided conditions at a box-constrained minimum.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Real Finset

structure Balance (Q : ℝ) (K : ℤ) (x c A : ℝ) : Prop where
  pos : 0 < A
  nn : 0 ≤ c
  down : Q^(-K) < x → c*x^2 ≤ A
  up : x < Q^K → A ≤ c*x^2

def term (c A y : ℝ) := c*y + A/y

variable {Q x c A : ℝ} {K k l : ℤ}

theorem term_change {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    term c A v - term c A u = (v-u) * (c - A/(v*u)) := by
  unfold term
  field_simp
  ring

theorem midpoint_scale (hq : 1 < Q) : Scale Q √Q := by
  have hp : 0 < Q := zero_lt_one.trans hq
  constructor
  · simpa using sqrt_lt_sqrt zero_le_one hq
  have h : Q < Q^2 := by nlinarith
  simpa [sqrt_sq hp.le] using sqrt_lt_sqrt hp.le h

namespace Balance

variable (h : Balance Q K x c A) (s : Scale Q √Q)
include h s

theorem strict (hr : Rounds Q √Q x k) (hl : -K ≤ l) (hlt : l < k) :
    term c A (Q^k) < term c A (Q^l) := by
  have hk := zpow_pos s.positive k
  have he := zpow_pos s.positive (k-1)
  have hm : Q^l * Q^k < x^2 := by
    calc
      _ ≤ Q^(k-1) * Q^k := mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ s.big.le (by omega)) hk.le
      _ = (√Q * Q^(k-1))^2 := by
        rw [mul_pow,sq_sqrt s.positive.le]
        have eq : Q^k = Q^(k-1)*Q := by rw [← zpow_add_one₀ s.positive.ne',sub_add_cancel]
        rw [eq]
        ring
      _ < _ := (sq_lt_sq₀ (mul_nonneg (sqrt_nonneg _) he.le)
        ((mul_nonneg (sqrt_nonneg _) he.le).trans hr.1.le)).mpr hr.1
  have hs := h.down (s.interior hr (hl.trans_lt hlt))
  have hlt' : c * (Q^l * Q^k) < A := by
    rcases h.nn.eq_or_lt with e|pos
    · rw [← e,zero_mul]
      exact h.pos
    exact (mul_lt_mul_of_pos_left hm pos).trans_le hs
  have pos := zpow_pos s.positive l
  rw [← sub_pos,term_change hk pos]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (zpow_lt_zpow_right₀ s.big hlt))
    (sub_neg.mpr ((lt_div_iff₀ (mul_pos pos hk)).mpr hlt'))

theorem weak (hr : Rounds Q √Q x k) (hl : l ≤ K) (hlt : k < l) :
    term c A (Q^k) ≤ term c A (Q^l) := by
  have hk := zpow_pos s.positive k
  have hm : x^2 ≤ Q^l * Q^k := by
    have hx : 0 ≤ x := (mul_nonneg (sqrt_nonneg _) (zpow_pos s.positive _).le).trans hr.1.le
    calc
      _ ≤ (√Q * Q^k)^2 := pow_le_pow_left₀ hx hr.2 _
      _ = Q^(k+1) * Q^k := by
        rw [mul_pow,sq_sqrt s.positive.le,zpow_add_one₀ s.positive.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ s.big.le (by omega)) hk.le
  have he := (h.up (s.exterior hr (hlt.trans_le hl))).trans (mul_le_mul_of_nonneg_left hm h.nn)
  have pos := zpow_pos s.positive l
  rw [← sub_nonneg,term_change hk pos]
  exact mul_nonneg (sub_nonneg.mpr (zpow_le_zpow_right₀ s.big.le hlt.le))
    (sub_nonneg.mpr ((div_le_iff₀ (mul_pos pos hk)).mpr he))

theorem least (hr : Rounds Q √Q x k) (hl : l ∈ Icc (-K) K) :
    term c A (Q^k) ≤ term c A (Q^l) ∧ (term c A (Q^l) ≤ term c A (Q^k) → k ≤ l) := by
  obtain ⟨hleft,hright⟩ := mem_Icc.mp hl
  rcases lt_trichotomy l k with lt | eq | gt
  · exact ⟨(h.strict s hr hleft lt).le,fun e ↦ ((h.strict s hr hleft lt).not_ge e).elim⟩
  · subst l; exact ⟨le_rfl,fun _ ↦ le_rfl⟩
  exact ⟨h.weak s hr hright gt,fun _ ↦ gt.le⟩

end Balance
end DegreeInvariants.Grid
