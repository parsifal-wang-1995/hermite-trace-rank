module

public import DegreeInvariants.ActiveMinors

/-!
# A finite subset certificate for the midpoint

Only the greedy property of the active sets at a strict gap is imported
as a hypothesis. It holds for matroid bases. The tests on z are positivity,
order of the Smith terms, equality of the total, and one inequality per
subset. There is no price optimality assumption.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Restriction
open Finset

variable {J : Type*} {S : Finset J}

def high (S : Finset J) (f : J → ℝ) (c : ℝ) := S.filter fun i => c ≤ f i

private theorem layer_zero {f g : J → ℝ}
    (hn : ∀ i ∈ S, 0 ≤ f i) (h : ∀ c, ∑ i ∈ high S f c, g i ≤ 0) :
    ∑ i ∈ S, g i * f i ≤ 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨j,hj,hmin⟩ := exists_min_image S f hs
    let T := S.filter fun i => f j < f i
    have ht : T ⊆ S := filter_subset _ _
    have hts : T ⊂ S := (Finset.ssubset_iff_of_subset ht).mpr
      ⟨j,hj,fun h => (lt_irrefl _ (mem_filter.mp h).2)⟩
    have neg : ∑ i ∈ T, g i ≤ 0 := by
      rcases T.eq_empty_or_nonempty with e|e
      · simp [e]
      obtain ⟨k,hk,hk'⟩ := exists_min_image T f e
      have he : T = high S f (f k) := by
        ext i
        constructor
        · intro hi
          exact mem_filter.mpr ⟨ht hi, hk' i hi⟩
        · intro hi
          obtain ⟨hi,hf⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨hi,(mem_filter.mp hk).2.trans_le hf⟩
      rw [he]
      exact h _
    let d := fun i => f i - f j
    have hd (i : J) (hi : i ∈ T) : 0 ≤ d i := sub_nonneg.mpr (hmin i (ht hi))
    have ht' (c : ℝ) : ∑ i ∈ high T d c, g i ≤ 0 := by
      by_cases hc : c ≤ 0
      · have e : high T d c = T := filter_true_of_mem fun i hi => hc.trans (hd i hi)
        rwa [e]
      have e : high T d c = high S f (c + f j) := by
        ext i
        simp only [high, T, mem_filter, d]
        constructor
        · exact fun h' => ⟨h'.1.1, le_sub_iff_add_le.mp h'.2⟩
        · exact fun h' => ⟨⟨h'.1,by linarith [h'.2]⟩,le_sub_iff_add_le.mpr h'.2⟩
      rw [e]
      exact h _
    have step := ih T hts hd ht'
    have he : ∑ i ∈ T, g i * d i = ∑ i ∈ S, g i * d i := by
      apply sum_subset ht
      intro i hi hni
      have hle : f i ≤ f j := le_of_not_gt fun hh => hni (mem_filter.mpr ⟨hi,hh⟩)
      simp [d, le_antisymm hle (hmin i hi)]
    rw [he] at step
    simp only [d,mul_sub,sum_sub_distrib,← sum_mul] at step
    have eq : high S f (f j) = S := filter_true_of_mem hmin
    have total := h (f j)
    rw [eq] at total
    linarith [mul_nonpos_of_nonpos_of_nonneg total (hn j hj)]

/-- Comparing a weight against all upper level sets is enough. -/
theorem dot_le {x y : J → ℝ} (f : J → ℝ)
    (he : ∑ i ∈ S, x i = ∑ i ∈ S, y i)
    (h : ∀ c, ∑ i ∈ high S f c, x i ≤ ∑ i ∈ high S f c, y i) :
    ∑ i ∈ S, x i * f i ≤ ∑ i ∈ S, y i * f i := by
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  obtain ⟨j,_,hmin⟩ := exists_min_image S f hs
  have hd (i : J) (hi : i ∈ S) : 0 ≤ f i - f j := sub_nonneg.mpr (hmin i hi)
  have hh (c : ℝ) :
      ∑ i ∈ high S (fun i => f i - f j) c, (x i-y i) ≤ 0 := by
    have heq : high S (fun i => f i - f j) c = high S f (c + f j) := by
      ext
      simp [high,le_sub_iff_add_le]
    rw [heq,sum_sub_distrib]
    exact sub_nonpos.mpr (h _)
  have h' := layer_zero (g := fun i => x i - y i) hd hh
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,he] at h'
  linarith

variable [DecidableEq J] {w : Finset J → ℝ} {z : J → ℝ}

/-- For each strict gap the active sets have the matroid greedy property.
Only the existence of a prefix maximizing set is required. -/
def Greedy (w : Finset J → ℝ) (S : Finset J) (z : J → ℝ) : Prop :=
  ∀ k ∈ range S.card, 0 < gap w S z k → ∀ f : J → ℝ, ∃ A,
    Active w S z (k+1) A ∧ ∀ B, Active w S z (k+1) B → ∀ c,
      ((high S f c) ∩ B).card ≤ ((high S f c) ∩ A).card

/-- The subset inequality can use different maximizing sets for different
subsets. For zero gap the choice is immaterial. -/
def Covers (w : Finset J → ℝ) (S : Finset J) (z : J → ℝ) : Prop :=
  ∀ T ⊆ S, ∃ B : ℕ → Finset J,
    (∀ k ∈ range S.card, 0 < gap w S z k → Active w S z (k+1) (B k)) ∧
    ∑ i ∈ T, z i ≤ ∑ k ∈ range S.card, gap w S z k * ((T ∩ B k).card : ℝ)

private theorem sum_gaps (u : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range m, (u k-u (k+1))*((k+1 : ℕ):ℝ)) + (m:ℝ)*u m =
      ∑ k ∈ range m, u k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,← ih]
    push_cast
    ring

theorem supports_of_covers (hg : Greedy w S z) (hc : Covers w S z)
    (hbal : trial w S z = ∑ i ∈ S, z i)
    (hsort : ∀ k ∈ range S.card, 0 ≤ gap w S z k) :
    Supports w S z := by
  classical
  intro f
  have ex (k : ℕ) : ∃ A, k ∈ range S.card → 0 < gap w S z k →
      Active w S z (k+1) A ∧ ∀ B, Active w S z (k+1) B → ∀ c,
        ((high S f c) ∩ B).card ≤ ((high S f c) ∩ A).card := by
    by_cases h : k ∈ range S.card ∧ 0 < gap w S z k
    · obtain ⟨A,ha⟩ := hg k h.1 h.2 f
      exact ⟨A,fun _ _ => ha⟩
    exact ⟨∅,fun hk he => False.elim (h ⟨hk,he⟩)⟩
  obtain ⟨A,ha⟩ := Classical.axiomOfChoice ex
  refine ⟨A,fun k hk he => (ha k hk he).1,?_⟩
  let y := fun i => ∑ k ∈ range S.card, if i ∈ A k then gap w S z k else 0
  have eq (T : Finset J) :
      ∑ i ∈ T, y i = ∑ k ∈ range S.card, gap w S z k * ((T ∩ A k).card : ℝ) := by
    unfold y
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro k _
    rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_comm]
  have full : ∑ i ∈ S, z i = ∑ i ∈ S, y i := by
    have e : term w S z S.card = 0 := by simp [term,level]
    have h := sum_gaps (term w S z) S.card
    rw [e,mul_zero,add_zero] at h
    rw [eq,← hbal]
    apply h.symm.trans
    refine sum_congr rfl ?_
    intro k hk
    rcases (hsort k hk).eq_or_lt with h0|h0
    · change gap w S z k * _ = _
      rw [← h0,zero_mul,zero_mul]
    obtain ⟨hs,he⟩ := mem_powersetCard.mp (ha k hk h0).1.1
    rw [inter_eq_right.mpr hs,he]
    rfl
  have high_le (t : ℝ) : ∑ i ∈ high S f t, z i ≤ ∑ i ∈ high S f t, y i := by
    obtain ⟨B,hb,he⟩ := hc (high S f t) (filter_subset _ _)
    rw [eq]
    refine he.trans (sum_le_sum ?_)
    intro k hk
    rcases (hsort k hk).eq_or_lt with h0|h0
    · rw [← h0,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((ha k hk h0).2 _ (hb k hk h0) t)) h0.le
  refine (dot_le f full high_le).trans_eq ?_
  unfold y
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k hk
  rcases (hsort k hk).eq_or_lt with h0|h0
  · simp [← h0]
  have hs := (mem_powersetCard.mp (ha k hk h0).1.1).1
  simp only [ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hs,mul_sum]

theorem rank_certificate (hw : Valid w) (hs : S.Nonempty) (hz : Positive S z)
    (hg : Greedy w S z) (hc : Covers w S z)
    (hbal : trial w S z = ∑ i ∈ S, z i)
    (hsort : ∀ k ∈ range S.card, 0 ≤ gap w S z k) :
    Reads w S (simplex S) ((∑ i ∈ S, z i)^2) :=
  active_reads hw hs hz hbal hsort (supports_of_covers hg hc hbal hsort)

end DegreeInvariants.Restriction
