module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Sharp separation of midpoint readings

Only the last pivot can change at the first differing set. Put
mass t on choosing a given column last. Its untouched contribution
to that coordinate lies between zero and 1-t. We bound the increase
of a square root, including the case of a dependent lower matrix.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Noise
open Real

def profile (u t : ℝ) := √(1-t+t*u)
def gap (u v t : ℝ) := profile u t - profile v t
def width (u v t : ℝ) := profile u t + profile v t

variable {t u v r b : ℝ}

theorem nonneg_mix (hu : 0 ≤ u) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 1-t+t*u :=
  add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 hu)

theorem positive_mix (hu : 0 < u) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < 1-t+t*u := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hu)

theorem profile_pos (hu : 0 < u) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < profile u t :=
  sqrt_pos_of_pos (positive_mix hu ht)

theorem gap_nonneg (huv : v ≤ u) (ht : 0 ≤ t) :
    0 ≤ gap u v t := sub_nonneg.mpr (sqrt_le_sqrt (by gcongr))

theorem width_pos (hu : 0 < u) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < width u v t := add_pos_of_pos_of_nonneg (profile_pos hu ht) (sqrt_nonneg _)

theorem cancel_width (hv : 0 ≤ v) (huv : v ≤ u) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    gap u v t * width u v t = t*(u-v) := by
  unfold gap width profile
  rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (nonneg_mix (hv.trans huv) ht),Real.sq_sqrt (nonneg_mix hv ht)]
  ring

theorem compare_term (hr : 1 ≤ r) (hb : b ≤ 1-t) (hu : 0 ≤ u)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    √(b+t*(r*u)) ≤ r * profile u t := by
  have h0 : 0 ≤ r := zero_le_one.trans hr
  rw [sqrt_le_iff,mul_pow,profile,Real.sq_sqrt (nonneg_mix hu ht)]
  refine ⟨mul_nonneg h0 (sqrt_nonneg _),?_⟩
  have h1 : 1 ≤ r^2 := by nlinarith
  have h2 : r ≤ r^2 := by nlinarith
  linarith only [hb,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg ht.1 hu)]

theorem transport (hr : 1 ≤ r) (hb : b ∈ Set.Icc 0 (1-t))
    (hv : 0 ≤ v) (huv : v < u) (ht : t ∈ Set.Icc (0:ℝ) 1) {w : ℝ}
    (hw : w ≤ r*v) :
    gap u v t ≤ √(b+t*(r*u)) - √(b+t*w) := by
  have h0 : 0 < r := zero_lt_one.trans_le hr
  have hu := hv.trans_lt huv
  have h1 := compare_term hr hb.2 hu.le ht
  have h2 := compare_term hr hb.2 hv ht
  apply le_trans _ (sub_le_sub_left (sqrt_le_sqrt (add_le_add_right
    (mul_le_mul_of_nonneg_left hw ht.1) b)) (√(b+t*(r*u))))
  let p := √(b+t*(r*u))
  let q := √(b+t*(r*v))
  have hp : 0 ≤ p-q :=
    sub_nonneg.mpr (sqrt_le_sqrt (by gcongr; exact ht.1))
  have he : (p-q)*(p+q) = r*(t*(u-v)) := by
    unfold p q
    rw [mul_comm,← sq_sub_sq,sq_sqrt (add_nonneg hb.1 (mul_nonneg ht.1 (mul_nonneg h0.le hu.le))),
      sq_sqrt (add_nonneg hb.1 (mul_nonneg ht.1 (mul_nonneg h0.le hv)))]
    ring
  have hw' : p+q ≤ r*width u v t := by
    rw [width,mul_add]
    exact add_le_add h1 h2
  apply le_of_mul_le_mul_right _ (mul_pos h0 (width_pos (v := v) hu ht))
  calc
    gap u v t * (r*width u v t) = (p-q)*(p+q) := by
      rw [he,mul_left_comm,cancel_width hv huv.le ht]
    _ ≤ (p-q)*(r*width u v t) := mul_le_mul_of_nonneg_left hw' hp

end DegreeInvariants.Noise
