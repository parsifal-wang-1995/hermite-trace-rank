module

public import DegreeInvariants.ProbabilityHierarchy

/-!
# One positive real moment is sufficient

T is the generating series of equal-depth survival probabilities
evaluated at t = q^(-s), 0 < t < 1. It has a geometric tail.
The elementary bound T < 2 after the first positive jump prevents
cancellation at the first differing Smith threshold, for every s > 0.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.RandomModulus
open Finset Restriction

def series (q : ℕ) (t : ℝ) (d : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1 / (1 - t / (q:ℝ)^(d 0))
  | n+1 => 1 + (t / (q:ℝ)^(d 0)) * series q t (shift d) n

variable {q n m : ℕ} {t : ℝ} {d e : ℕ → ℕ}

theorem factor_bounds (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1) (j : ℕ) :
    0 < t/(q:ℝ)^j ∧ t/(q:ℝ)^j < 1 ∧ (0 < j → t/(q:ℝ)^j < 1/2) := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr
    (hu.trans_le (one_le_pow₀ (by linarith))),?_⟩
  intro hj
  have he : (q:ℝ) ≤ (q:ℝ)^j := le_self_pow₀ (by linarith) hj.ne'
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem series_bounds (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1) (hd : Monotone d) (n : ℕ) :
    1 < series q t d n ∧ (0 < d 0 → series q t d n < 2) := by
  induction n generalizing d with
  | zero =>
    rw [series]
    obtain ⟨h1,h2,h3⟩ := factor_bounds hq ht hu (d 0)
    constructor
    · exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
    exact fun h ↦ (div_lt_iff₀ (by linarith)).mpr (by linarith [h3 h])
  | succ n ih =>
    rw [series]
    obtain ⟨h1,_,h3⟩ := factor_bounds hq ht hu (d 0)
    obtain ⟨h4,h5⟩ := ih (d := shift d) (fun _ _ h ↦ hd (Nat.succ_le_succ h))
    refine ⟨lt_add_of_pos_right _ (mul_pos h1 (by linarith)),fun h ↦ ?_⟩
    have hb := h5 (h.trans_le (hd (Nat.zero_le (0+1))))
    nlinarith [h3 h]

theorem series_drop (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1) (hd : Stable d n) :
    series q t d n = 1 + (t / (q:ℝ)^(d 0)) * series q t (shift d) (n-1) := by
  cases n with
  | zero =>
    simp only [Nat.zero_sub,series,show shift d 0 = d 0 from hd _ (Nat.zero_le _)]
    have h : (1 - t / (q:ℝ)^(d 0)) ≠ 0 :=
      sub_ne_zero.mpr (factor_bounds hq ht hu (d 0)).2.1.ne'
    generalize t / (q:ℝ)^(d 0) = a at h ⊢
    field_simp
    ring
  | succ n => rfl

theorem series_lt (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1)
    (hd : Monotone d) (he : Monotone e) (sd : Stable d n) (se : Stable e m)
    (h : d 0 < e 0) : series q t e m < series q t d n := by
  have hp : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (0:ℝ) < q := by linarith
  rw [series_drop hq ht hu sd,series_drop hq ht hu se]
  apply add_lt_add_right
  have h1 := (series_bounds hq ht hu (d := shift d)
    (fun _ _ h ↦ hd (Nat.succ_le_succ h)) (n-1)).1
  have h2 := (series_bounds hq ht hu (d := shift e)
    (fun _ _ h ↦ he (Nat.succ_le_succ h)) (m-1)).2
    ((Nat.zero_le _).trans_lt (h.trans_le (he (Nat.zero_le (0+1)))))
  have h3 := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ q) (show d 0+1 ≤ e 0 from h)
  rw [pow_succ] at h3
  have h4 : 2 * (q:ℝ)^(d 0) ≤ (q:ℝ)^(e 0) :=
    (mul_le_mul_of_nonneg_right hp (by positivity)).trans (by rw [mul_comm]; exact h3)
  calc
    _ < t / (q:ℝ)^(e 0) * 2 := mul_lt_mul_of_pos_left h2 (by positivity)
    _ ≤ t / (q:ℝ)^(d 0) := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 ht.le
    _ < _ := lt_mul_of_one_lt_right (by positivity) h1

theorem series_head (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1)
    (hd : Monotone d) (he : Monotone e) (sd : Stable d n) (se : Stable e m)
    (hh : series q t d n = series q t e m) : d 0 = e 0 := by
  rcases lt_trichotomy (d 0) (e 0) with h|h|h
  · exact (hh.symm.not_lt (series_lt hq ht hu hd he sd se h)).elim
  · exact h
  exact (hh.not_lt (series_lt hq ht hu he hd se sd h)).elim

theorem series_injective (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1)
    (hd : Monotone d) (he : Monotone e) (sd : Stable d n) (se : Stable e m)
    (hh : series q t d n = series q t e m) : d = e := by
  funext j
  induction j generalizing d e n m with
  | zero => exact series_head hq ht hu hd he sd se hh
  | succ j ih =>
    have h0 := series_head hq ht hu hd he sd se hh
    rw [series_drop hq ht hu sd,series_drop hq ht hu se,h0] at hh
    have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    exact ih (d := shift d) (e := shift e)
      (fun _ _ h ↦ hd (Nat.succ_le_succ h)) (fun _ _ h ↦ he (Nat.succ_le_succ h))
      sd.shifted se.shifted (mul_left_cancel₀ (by positivity) (add_left_cancel hh))

end DegreeInvariants.RandomModulus
