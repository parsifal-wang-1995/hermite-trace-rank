module

public import DegreeInvariants.ReadingGap
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Equal last-column probabilities give the exact worst case

A supporting line for √(1-t+tu) - √(1-t+tv) follows by taking
the reciprocal of a positive sum of two square roots. No calculus
or probabilistic limit is used in the midpoint inequality.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Noise
open Real Finset

variable {u v t p : ℝ}

def rate (u p : ℝ) := (1-u)/(2*profile u p)

theorem profile_tangent (hu : 0 ≤ u) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hp' : p < 1 ∨ 0 < u) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    profile u t ≤ profile u p - rate u p * (t-p) := by
  have h : 0 < profile u p := by
    rcases hp' with h|h
    · exact sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hp.1 hu))
    exact profile_pos h hp
  have hq : profile u t ^ 2 = 1-t+t*u := sq_sqrt (nonneg_mix hu ht)
  have hr : profile u p ^ 2 = 1-p+p*u := sq_sqrt (nonneg_mix hu hp)
  unfold rate
  field_simp
  nlinarith only [hq,hr,sq_nonneg (profile u t-profile u p)]

theorem supporting_gap (hv : 0 ≤ v) (hvu : v < u) (hu : u ≤ 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hp' : p < 1 ∨ 0 < v) :
    ∃ slope : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1,
       gap u v p + slope*(t-p) ≤ gap u v t := by
  let d := width u v p
  let c := rate u p+rate v p
  have hd : 0 < d := width_pos (hv.trans_lt hvu) hp
  have hc : 0 ≤ c := by
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hu) (by unfold profile; positivity))
      (div_nonneg (sub_nonneg.mpr (hvu.le.trans hu)) (by unfold profile; positivity))
  refine ⟨(u-v)*(d+p*c)/d^2,?_⟩
  intro t ht
  have hwd : width u v t ≤ d - c * (t-p) := by
    unfold d c width
    linarith only [profile_tangent (hv.trans hvu.le) hp (.inr (hv.trans_lt hvu)) ht,
      profile_tangent hv hp hp' ht]
  have h0 : gap u v p*d = p*(u-v) := cancel_width hv hvu.le hp
  have hs := mul_nonneg (mul_nonneg (sub_nonneg.mpr hvu.le) hc) (sq_nonneg (t-p))
  have hw := mul_le_mul_of_nonneg_left hwd (mul_nonneg ht.1 (sub_nonneg.mpr hvu.le))
  have aux := mul_nonneg (gap_nonneg hvu.le ht.1) (sq_nonneg (d-width u v t))
  have ha : gap u v t*d^2 ≥ t*(u-v)*(2*d-width u v t) := by
    rw [← cancel_width hv hvu.le ht]
    linarith only [aux]
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  rw [add_mul,mul_right_comm _ (t-p),div_mul_cancel₀ _ (ne_of_gt (pow_pos hd 2))]
  linarith only [ha,hs,hw,congrArg (fun z ↦ z*d) h0]

variable {I : Type*} [Fintype I]

theorem at_mean [Nonempty I] {t : I → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (mass : ∑ i, t i = 1)
    (hv : 0 ≤ v) (hvu : v < u) (hu : u ≤ 1) :
    let n := (Fintype.card I : ℝ)
    n * gap u v (1/n) ≤ ∑ i, gap u v (t i) := by
  intro n
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hn' : 0 < n := zero_lt_one.trans_le hn
  rcases hn.eq_or_lt with h|h
  · have ho : Fintype.card I = 1 := by unfold n at h; exact_mod_cast h.symm
    obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp ho
    have he : (univ : Finset I) = {i} := by ext j; simp [hi j]
    rw [he, sum_singleton] at mass
    rw [he, sum_singleton,mass,← h,one_div,inv_one,one_mul]
  have hp : (1/n) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(one_div_pos.mpr hn').le,(one_div_le_one_div_of_le zero_lt_one hn).trans (by norm_num)⟩
  have hp' : 1/n < 1 := (div_lt_self zero_lt_one h)
  obtain ⟨b,hb⟩ := supporting_gap hv hvu hu hp (.inl hp')
  have hsum := sum_le_sum (s := univ) fun i _ ↦ hb (t i) (ht i)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, mass, sum_const, sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul] at hsum
  change n * _ + b * (1-n*(1/n)) ≤ _ at hsum
  simpa only [mul_one_div_cancel hn'.ne',sub_self,mul_zero,add_zero] using hsum

end DegreeInvariants.Noise
