module

public import DegreeInvariants.MinorPricing

/-!
# Optimality from active minors, without differentiation

A price certificate is a supporting inequality for the active sets.
The proof works directly on the prescribed-column table. It includes
dependent columns and zero Smith terms. A companion file derives the
supporting inequality from finite base constraints and greedy choices.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Restriction
open Finset

variable {J : Type*} [DecidableEq J]
variable {S : Finset J} {w : Finset J → ℝ} {d z : J → ℝ} {k : ℕ}

def gap (w : Finset J → ℝ) (S : Finset J) (z : J → ℝ) (k : ℕ) :=
  term w S z k - term w S z (k+1)

def Active (w : Finset J → ℝ) (S : Finset J) (z : J → ℝ)
    (k : ℕ) (A : Finset J) : Prop :=
  A ∈ S.powersetCard k ∧ level w S z k = w A * ∏ i ∈ S \ A, z i

def logChange (w : Finset J → ℝ) (S : Finset J) (z d : J → ℝ) (k : ℕ) : ℝ :=
  Real.log (level w S d k) - Real.log (level w S z k) -
    ∑ i ∈ S, (Real.log (d i) - Real.log (z i))

theorem free_nonneg (hw : Valid w) (hz : Positive S z) (k : ℕ) :
    0 ≤ level w S z k := by
  by_cases hk : k ≤ S.card
  · obtain ⟨A,_,he⟩ := level_attained w z hk
    rw [he]
    exact mul_nonneg (hw.nonneg A) (prod_nonneg fun i hi => (hz i (sdiff_subset hi)).le)
  simp [level,hk]

theorem term_nonneg (hw : Valid w) (hz : Positive S z) (k : ℕ) :
    0 ≤ term w S z k := div_nonneg (free_nonneg hw hz _) (free_nonneg hw hz _)

theorem term_pos_levels (hw : Valid w) (hz : Positive S z) (ht : 0 < term w S z k) :
    0 < level w S z k ∧ 0 < level w S z (k+1) := by
  constructor
  · refine (free_nonneg hw hz k).lt_of_ne ?_
    intro e
    simp [term,← e] at ht
  · refine (free_nonneg hw hz (k+1)).lt_of_ne ?_
    intro e
    simp [term,← e] at ht

theorem Active.positive (hz : Positive S z) {A : Finset J}
    (h : Active w S z k A) (hp : 0 < level w S z k) : 0 < w A := by
  rw [h.2] at hp
  exact pos_of_mul_pos_left hp (prod_nonneg fun i hi => (hz i (sdiff_subset hi)).le)

theorem level_pos_change (hz : Positive S z) (hd : Positive S d)
    (hp : 0 < level w S z k) : 0 < level w S d k := by
  have hk : k ≤ S.card := le_of_not_gt (fun h => by simp [level,h.not_ge] at hp)
  obtain ⟨A,hA,he⟩ := level_attained w z hk
  have h : Active w S z k A := ⟨hA,he⟩
  exact (mul_pos (h.positive hz hp) (prod_pos fun i hi => hd i (sdiff_subset hi))).trans_le
    (level_le_of_mem hA)

theorem Active.lower (hz : Positive S z) (hd : Positive S d)
    {A : Finset J} (h : Active w S z k A) (hp : 0 < level w S z k) :
    (∑ i ∈ A, (Real.log (z i) - Real.log (d i))) ≤ logChange w S z d k := by
  have hs := (mem_powersetCard.mp h.1).1
  have ha := h.positive hz hp
  have pd : 0 < ∏ i ∈ S \ A, d i := prod_pos fun i hi => hd i (sdiff_subset hi)
  have pz : 0 < ∏ i ∈ S \ A, z i := prod_pos fun i hi => hz i (sdiff_subset hi)
  have he := Real.log_le_log (mul_pos ha pd) (level_le_of_mem h.1)
  rw [Real.log_mul ha.ne' pd.ne',Real.log_prod (fun i hi => (hd i (sdiff_subset hi)).ne')] at he
  rw [logChange,h.2,Real.log_mul ha.ne' pz.ne',
    Real.log_prod (fun i hi => (hz i (sdiff_subset hi)).ne'),
    sum_sub_distrib,sum_sub_distrib]
  linarith [sum_sdiff (f := fun i => Real.log (z i)) hs,
    sum_sdiff (f := fun i => Real.log (d i)) hs]

private theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (Real.log x - Real.log y) ≤ x - y := by
  rw [← Real.log_div hx.ne' hy.ne']
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos hx hy)) hy.le
  rwa [mul_sub,mul_div_cancel₀ _ hy.ne',mul_one] at h

theorem term_change (hw : Valid w) (hz : Positive S z) (hd : Positive S d) (k : ℕ) :
    term w S z k * (logChange w S z d (k+1) - logChange w S z d k) ≤
    term w S d k - term w S z k := by
  rcases (term_nonneg hw hz k).eq_or_lt with h|h
  · rw [← h,zero_mul,sub_zero]
    exact term_nonneg hw hd k
  obtain ⟨h₀,h₁⟩ := term_pos_levels hw hz h
  have p₀ := level_pos_change hz hd h₀
  have p₁ := level_pos_change hz hd h₁
  have t := log_tangent (show 0 < term w S d k from div_pos p₁ p₀) h
  refine le_trans (le_of_eq ?_) t
  congr 1
  rw [term,term,Real.log_div p₁.ne' p₀.ne',Real.log_div h₁.ne' h₀.ne']
  unfold logChange
  ring

private theorem by_parts (u L : ℕ → ℝ) (h : L 0 = 0) (m : ℕ) :
    ∑ k ∈ range m, u k * (L (k+1)-L k) =
      (∑ k ∈ range m, (u k-u (k+1))*L (k+1)) + u m * L m := by
  induction m with
  | zero => simp [h]
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    ring

theorem gap_change (hw : Valid w) (hz : Positive S z) (hd : Positive S d) :
    ∑ k ∈ range S.card, gap w S z k * logChange w S z d (k+1) ≤
      trial w S d - trial w S z := by
  have hzero : logChange w S z d 0 = 0 := by
    rw [logChange,level_zero hw,level_zero hw,
      Real.log_prod (fun i hi => (hd i hi).ne'),
      Real.log_prod (fun i hi => (hz i hi).ne'),sum_sub_distrib,sub_self]
  have endzero : term w S z S.card = 0 := by simp [term,level]
  have he := by_parts (term w S z) (logChange w S z d) hzero S.card
  rw [endzero,zero_mul,add_zero] at he
  unfold gap
  rw [← he]
  have hm := sum_le_sum (s := range S.card) fun k _ => term_change hw hz hd k
  rw [sum_sub_distrib] at hm
  exact hm

/-- One may, for each direction f, choose suitable active sets at the
strict gaps. The other sets get coefficient zero. -/
def Supports (w : Finset J → ℝ) (S : Finset J) (z : J → ℝ) : Prop :=
  ∀ f : J → ℝ, ∃ A : ℕ → Finset J,
    (∀ k ∈ range S.card, 0 < gap w S z k → Active w S z (k+1) (A k)) ∧
    ∑ i ∈ S, z i * f i ≤ ∑ k ∈ range S.card, gap w S z k * ∑ i ∈ A k, f i

theorem active_minimum (hw : Valid w) (hz : Positive S z)
    (hsort : ∀ k ∈ range S.card, 0 ≤ gap w S z k)
    (hsupp : Supports w S z) (hd : Positive S d) :
    trial w S z + (∑ i ∈ S, z i) ≤ trial w S d + ∑ i ∈ S, d i := by
  let f := fun i => Real.log (z i)-Real.log (d i)
  obtain ⟨A,ha,he⟩ := hsupp f
  have termwise (i : J) (hi : i ∈ S) : z i - d i ≤ z i * f i := by
    unfold f
    linarith [log_tangent (hd i hi) (hz i hi)]
  have hcost := sum_le_sum termwise
  rw [sum_sub_distrib] at hcost
  have hb : ∑ k ∈ range S.card, gap w S z k * ∑ i ∈ A k, f i ≤
      ∑ k ∈ range S.card, gap w S z k * logChange w S z d (k+1) := by
    apply sum_le_sum
    intro k hk
    rcases (hsort k hk).eq_or_lt with hg|hg
    · rw [← hg,zero_mul,zero_mul]
    have hp : 0 < term w S z k := (term_nonneg hw hz _).trans_lt (sub_pos.mp hg)
    exact mul_le_mul_of_nonneg_left ((ha k hk hg).lower hz hd (term_pos_levels hw hz hp).2)
      hg.le
  linarith [gap_change hw hz hd]

theorem active_reads (hw : Valid w) (hs : S.Nonempty) (hz : Positive S z)
    (hbal : trial w S z = ∑ i ∈ S, z i)
    (hsort : ∀ k ∈ range S.card, 0 ≤ gap w S z k)
    (hsupp : Supports w S z) :
    Reads w S (simplex S) ((∑ i ∈ S, z i)^2) :=
  of_free_price hs hz hbal (fun _ hd => active_minimum hw hz hsort hsupp hd)

end DegreeInvariants.Restriction
