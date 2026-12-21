module

public import DegreeInvariants.PriceEnvelope

/-!
# A continuous choice for each coordinate of the dual problem

Clamping a square root takes care of a zero coefficient without
introducing a singularity. The exact remainder identity proves
strict minimality, also at either wall.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Real

def opt (l r A c : ℝ) := max l √(A / max c (A/r^2))

variable {l r A c : ℝ}

theorem opt_pos (hl : 0 < l) (r A c : ℝ) : 0 < opt l r A c := hl.trans_le (le_max_left _ _)

theorem opt_cont (hr : 0 < r) (ha : 0 < A) (l : ℝ) : Continuous (opt l r A) := by
  have hn (x : ℝ) : max x (A/r^2) ≠ 0 :=
    ne_of_gt ((div_pos ha (pow_pos hr _)).trans_le (le_max_right _ _))
  exact continuous_const.max (continuous_const.div
    (continuous_id.max continuous_const) hn).sqrt

theorem opt_inside (hl : 0 < l) (hle : l ≤ r) (ha : 0 < A) (c : ℝ) :
    l ≤ opt l r A c ∧ opt l r A c ≤ r := by
  have hr := hl.trans_le hle
  have hp := div_pos ha (pow_pos hr 2)
  refine ⟨le_max_left _ _,max_le hle ((sqrt_le_left hr.le).mpr ?_)⟩
  exact (div_le_div_of_nonneg_left ha.le hp (le_max_right c _)).trans_eq
    (by rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ ha.ne'])

variable {Q : ℝ} {K : ℤ}

theorem opt_balance (hr : 0 < Q^K) (ha : 0 < A) (hc : 0 ≤ c) :
    Balance Q K (opt (Q^(-K)) (Q^K) A c) c A := by
  let d := max c (A/(Q^K)^2)
  have hd : 0 < d := (div_pos ha (pow_pos hr _)).trans_le (le_max_right _ _)
  have he : d * √(A / d)^2 = A := by
    rw [sq_sqrt (div_pos ha hd).le,mul_div_cancel₀ _ hd.ne']
  refine ⟨ha,hc,?_,?_⟩
  · intro h
    have eq : opt (Q^(-K)) (Q^K) A c = √(A / d) := by
      exact max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le
    rw [eq]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans_eq he
  intro h
  have hs : √(A/d) < Q^K := (le_max_right _ _).trans_lt h
  have eq : d = c := by
    apply max_eq_left
    by_contra! hn
    have e : d = A/(Q^K)^2 := max_eq_right hn.le
    rw [e,div_div_eq_mul_div,mul_div_cancel_left₀ _ ha.ne',sqrt_sq hr.le] at hs
    exact hs.false
  conv => rhs; lhs; rw [← eq]
  exact he.symm.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right _ _) _) hd.le)

theorem scalar_gap {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (term c A v - term c A u) * (u^2*v) =
      v * ((v-u)*(c*u^2-A)) + A*(v-u)^2 := by
  rw [term_change hu hv]
  field_simp
  ring

theorem Balance.strict_on_box {u v : ℝ} (hl : 0 < Q^(-K))
    (hu : Q^(-K) ≤ u ∧ u ≤ Q^K) (hv : Q^(-K) ≤ v ∧ v ≤ Q^K)
    (bal : Balance Q K u c A) (ne : v ≠ u) : term c A u < term c A v := by
  have pu := hl.trans_le hu.1
  have pv := hl.trans_le hv.1
  have h : 0 ≤ (v-u)*(c*u^2-A) := by
    rcases ne.lt_or_gt with lt|gt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lt.le)
        (sub_nonpos.mpr (bal.down (hv.1.trans_lt lt)))
    exact mul_nonneg (sub_nonneg.mpr gt.le)
      (sub_nonneg.mpr (bal.up (gt.trans_le hv.2)))
  have ht := add_pos_of_nonneg_of_pos (mul_nonneg pv.le h)
    (mul_pos bal.pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))
  rw [← scalar_gap pu pv] at ht
  exact sub_pos.mp (pos_of_mul_pos_left ht (mul_pos (pow_pos pu _) pv).le)

theorem Balance.min_box {u v : ℝ} (bal : Balance Q K u c A) (hl : 0 < Q^(-K))
    (hu : Q^(-K) ≤ u ∧ u ≤ Q^K) (hv : Q^(-K) ≤ v ∧ v ≤ Q^K) :
    term c A u ≤ term c A v := by
  by_cases ne : v = u
  · rw [ne]
  exact (bal.strict_on_box hl hu hv ne).le

end DegreeInvariants.Grid
