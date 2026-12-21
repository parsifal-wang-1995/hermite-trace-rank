module

public import DegreeInvariants.CopyBound
public import Mathlib.Data.Fintype.Card

/-!
# Adjacent count windows and a lower bound on preselected measurements

The two slopes change only at the central crossing. Its right-hand
ratio at size N and the initial ratio at size N+1 are compared by a
positive polynomial identity. Separation at one query can occur for at
most one family member.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.CopyBound

theorem adjacent {z x c d h v w : ℝ}
    (hz : 0 < z) (hu : z ≤ 1) (hx : 0 < x)
    (hd : 0 < d) (hc : d ≤ c) (hw : 0 < w)
    (hv : z*w ≤ v) (hh : v ≤ h) :
    z * ((1+c*x+w*x^2)/(z*d*x+h*x^2)) ≤
        (1+z*c*x+z^2*v*x^2)/(z*d*x+z^2*h*x^2) := by
  have hv' := (mul_pos hz hw).trans_le hv
  have hh' := hv'.trans_le hh
  have hcw : z*d*w ≤ h*c := by
    rw [mul_right_comm]
    exact mul_le_mul (hv.trans hh) hc hd.le hh'.le
  have e : 0 ≤ 1-z := sub_nonneg.mpr hu
  have e2 : 0 ≤ 1-z^2 := sub_nonneg.mpr (pow_le_one₀ hz.le hu)
  have e3 : 0 ≤ 1-z^3 := sub_nonneg.mpr (pow_le_one₀ hz.le hu)
  have e4 : 0 ≤ v-z*w := sub_nonneg.mpr hv
  have e5 : 0 ≤ h*c-z*d*w := sub_nonneg.mpr hcw
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  convert (show 0 ≤ x*z*d*(1-z) + x^2*h*(1-z^3)
      + x^3*(z*(1-z^2)*(h*c-z*d*w)+z^3*d*(v-z*w))
      + x^4*z^2*h*(v-z*w) by positivity) using 1
  ring

theorem separation {q r s : ℝ} (hq : 0 < q) (hu : q < 1)
    (hr : 0 < r) (h : q^7*r ≤ s) (k : ℕ) :
    r/q^k < s/q^(k+10) := by
  rw [div_lt_div_iff₀ (pow_pos hq _) (pow_pos hq _),pow_add]
  have h' : q^10 < q^7 := by
    rw [show 10 = 7+3 by decide,pow_add]
    apply mul_lt_of_lt_one_right (pow_pos hq _)
    have hk := pow_le_pow_of_le_one hq.le hu.le (by decide : 1 ≤ 3)
    rw [pow_one] at hk
    exact hk.trans_lt hu
  have h'' := (mul_lt_mul_of_pos_right h' hr).trans_le h
  nlinarith only [mul_lt_mul_of_pos_right h'' (pow_pos hq k)]

theorem needed {I J : Type*} [Fintype I] [Fintype J]
    (detect : J → I → Prop) (all : ∀ i, ∃ j, detect j i)
    (one : ∀ j i k, detect j i → detect j k → i = k) :
    Fintype.card I ≤ Fintype.card J := by
  choose f hf using all
  apply Fintype.card_le_of_injective f
  intro i k h
  exact one _ i k (h ▸ hf i : detect (f k) i) (hf k)

end DegreeInvariants.CopyBound
