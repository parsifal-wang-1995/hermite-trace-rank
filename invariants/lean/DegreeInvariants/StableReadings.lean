module

public import DegreeInvariants.GapJensen

/-!
# Exact and dimension-free gaps at the midpoint

The input consists of the coupled pivot averages from the first
different restriction. The last marginal is either raised by at
least one or replaced by dependence. Padding by zero probability
allows the cardinality to be the requested observation order.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Noise
open Real Finset

variable {I : Type*} [Fintype I] [Nonempty I]
variable {u v : ℝ}

def delta (n u v : ℝ) := n*gap u v (1/n)

theorem tail_bound {n : ℝ} (hn : 1 ≤ n)
    (hv : 0 ≤ v) (hvu : v < u) (hu : u ≤ 1) :
    (u-v)/2 ≤ delta n u v := by
  have hn' := zero_lt_one.trans_le hn
  have hp : (1/n) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(one_div_pos.mpr hn').le,(one_div_le_one_div_of_le zero_lt_one hn).trans (by norm_num)⟩
  have ub (a : ℝ) (h : a ≤ 1) : profile a (1/n) ≤ 1 := by
    rw [profile,sqrt_le_iff]
    exact ⟨zero_le_one,by nlinarith [mul_le_mul_of_nonneg_left h hp.1]⟩
  have w : width u v (1/n) ≤ 2 := by
    unfold width
    linarith [ub u hu,ub v (hvu.le.trans hu)]
  have id : delta n u v * width u v (1/n) = u-v := by
    rw [delta,mul_assoc,cancel_width hv hvu.le hp,← mul_assoc,
      mul_one_div_cancel hn'.ne',one_mul]
  have hpos : 0 ≤ delta n u v := mul_nonneg hn'.le (gap_nonneg hvu.le hp.1)
  nlinarith

/-- The common part b of each coordinate comes from the orders
that do not place this column last. On the others the two pivot
weights are p and w. The same mixture is feasible for the upper
problem and assumed optimal in the lower problem. -/
structure Coupling (t b p w : I → ℝ) (upper lower : ℝ) : Prop where
  prob : ∀ i, t i ∈ Set.Icc (0:ℝ) 1
  mass : ∑ i, t i = 1
  preceding : ∀ i, b i ∈ Set.Icc 0 (1-t i)
  larger : (∑ i, √(b i+t i*p i)) ≤ upper
  smaller : lower = ∑ i, √(b i+t i*w i)

variable {t b p w : I → ℝ} {upper lower : ℝ}

theorem Coupling.sharp (h : Coupling t b p w upper lower)
    (hv : 0 ≤ v) (hvu : v < u) (hu : u ≤ 1)
    (hp : ∀ i, u ≤ p i) (hw : ∀ i, w i ≤ (p i/u)*v) :
    delta (Fintype.card I) u v ≤ upper-lower := by
  have pu := hv.trans_lt hvu
  have ht (i : I) : gap u v (t i) ≤ √(b i+t i*p i)-√(b i+t i*w i) := by
    have hr : 1 ≤ p i/u := (one_le_div pu).mpr (hp i)
    have hh := transport hr (h.preceding i) hv hvu (h.prob i) (hw i)
    rwa [div_mul_cancel₀ _ pu.ne'] at hh
  have hd := sum_le_sum (s := univ) fun i _ ↦ ht i
  rw [sum_sub_distrib,← h.smaller] at hd
  exact (at_mean h.prob h.mass hv hvu hu).trans
    (hd.trans (sub_le_sub h.larger le_rfl))

def exact_margin (n q : ℝ) (B : ℕ) :=
  min (delta n (q^B) (q^B*q)) (delta n (q^(B+1)) 0)

def uniform_margin (q : ℝ) (B : ℕ) := min ((q^B-q^B*q)/2) (q^(B+1)/2)

theorem two_cases {q : ℝ} {B : ℕ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (h : Coupling t b p w upper lower)
    (cases : (∀ i, q^B ≤ p i ∧ w i ≤ q*p i) ∨
             (∀ i, q^(B+1) ≤ p i ∧ w i = 0)) :
    uniform_margin q B ≤ exact_margin (Fintype.card I) q B ∧
     exact_margin (Fintype.card I) q B ≤ upper-lower := by
  have hn : 1 ≤ (Fintype.card I : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have pos (i : ℕ) : 0 < q^i := pow_pos hq.1 _
  have le (i : ℕ) : q^i ≤ 1 := pow_le_one₀ hq.1.le hq.2.le
  have lt : q^B*q < q^B := mul_lt_of_lt_one_right (pos B) hq.2
  have nonneg := mul_nonneg (pos B).le hq.1.le
  constructor
  · have h1 := tail_bound hn nonneg lt (le B)
    have h2 := tail_bound hn (v := 0) le_rfl (pos (B+1)) (le (B+1))
    rw [sub_zero] at h2
    exact min_le_min h1 h2
  rcases cases with hq'|hq'
  · apply (min_le_left _ _).trans
    apply h.sharp nonneg lt (le B) (fun i ↦ (hq' i).1)
    intro i
    rw [← mul_assoc,div_mul_cancel₀ _ (pos B).ne',mul_comm]
    exact (hq' i).2
  apply (min_le_right _ _).trans
  exact h.sharp le_rfl (pos (B+1)) (le (B+1)) (fun i ↦ (hq' i).1)
    (fun i ↦ by rw [(hq' i).2,mul_zero])

end DegreeInvariants.Noise
