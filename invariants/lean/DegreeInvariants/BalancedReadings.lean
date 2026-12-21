module

public import DegreeInvariants.ChamberDegree
public import DegreeInvariants.ActiveMinors

/-!
# A sufficient certificate for one full reading of a constant matrix

Suppose all weights are zero or one and no unit minor has size above r.
If every price vector admits a unit basis of cost at most r times the
average price, the squared reading on n columns is n r.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset Restriction

variable {E : Type} [DecidableEq E] {w : Finset E → ℝ} {S : Finset E} {r : ℕ}

structure Balanced (w : Finset E → ℝ) (S : Finset E) (r : ℕ) : Prop where
  valid : Valid w
  pos : 0 < r
  upper : ∀ A ⊆ S, r < A.card → w A = 0
  average : ∀ d : E → ℝ, ∃ A ⊆ S, A.card = r ∧ w A = 1 ∧
    (S.card:ℝ) * (∑ i ∈ A, d i) ≤ (r:ℝ) * ∑ i ∈ S, d i

omit [DecidableEq E] in
theorem Balanced.size (h : Balanced w S r) : r ≤ S.card := by
  obtain ⟨A,ha,he,_⟩ := h.average (fun _ ↦ 0)
  exact he ▸ card_le_card ha

theorem Balanced.full (h : Balanced w S r) (k : ℕ) :
    level w S (fun _ ↦ 1) k = if k ≤ r then 1 else 0 := by
  split
  next hk =>
    obtain ⟨A,ha,he,hw,_⟩ := h.average (fun _ ↦ 0)
    obtain ⟨B,hm⟩ := powersetCard_nonempty.mpr (he.symm ▸ hk : k ≤ A.card)
    obtain ⟨hb,hk'⟩ := mem_powersetCard.mp hm
    have hm := level_le_of_mem (w := w) (d := fun _ ↦ 1)
      (mem_powersetCard.mpr ⟨hb.trans ha,hk'⟩)
    rw [prod_const_one,mul_one] at hm
    exact le_antisymm (level_bounds h.valid (fun _ _ ↦ ⟨zero_lt_one,le_rfl⟩) _
      (hk.trans h.size)).1.2 (hw.symm.trans_le ((h.valid.anti hb).trans hm))
  next hk =>
    by_cases hs : k ≤ S.card
    · obtain ⟨A,ha,he⟩ := level_attained w (fun _ ↦ 1) hs
      obtain ⟨hs,hk'⟩ := mem_powersetCard.mp ha
      rw [he,h.upper A hs (by omega),zero_mul]
    simp [level,hs]

theorem Balanced.terms (h : Balanced w S r) (k : ℕ) :
    term w S (fun _ ↦ 1) k = if k < r then 1 else 0 := by
  rw [term,h.full,h.full]
  split_ifs <;> norm_num <;> omega

theorem Balanced.unit_price (h : Balanced w S r) :
    trial w S (fun _ ↦ 1) = (r:ℝ) := by
  change ∑ k ∈ range S.card, term w S (fun _ ↦ 1) k = _
  simp only [h.terms]
  rw [← sum_filter,show (range S.card).filter (· < r) = range r by
    ext; simp; have := h.size; omega]
  simp

theorem Balanced.optimal (h : Balanced w S r) (d : E → ℝ) (hd : d ∈ simplex S) :
    (S.card:ℝ)*r ≤ trial w S d := by
  let n : ℝ := S.card
  let x := fun i ↦ n*d i
  let u := fun _ : E ↦ (1:ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (h.pos.trans_le h.size)
  have hx : Positive S x := fun i hi ↦ mul_pos hn (hd.1 i hi)
  have hu : Positive S u := fun _ _ ↦ zero_lt_one
  obtain ⟨A,ha,hr,hw,hb⟩ := h.average d
  have active : Active w S u r A := by
    refine ⟨mem_powersetCard.mpr ⟨ha,hr⟩,?_⟩
    simp only [u,h.full,le_refl,ite_true,hw,prod_const_one,one_mul]
  have hl : 0 ≤ logChange w S u x r := by
    apply le_trans _ (active.lower hu hx (by simp [u,h.full]))
    have he : ∑ i ∈ A, (x i - 1) ≤ 0 := by
      rw [hd.2,mul_one] at hb
      simpa [x,n,sum_sub_distrib,← mul_sum,hr,sub_nonpos] using hb
    have e := sum_le_sum (s := A) (fun i hi ↦ Real.log_le_sub_one_of_pos (hx i (ha hi)))
    simp only [u,Real.log_one,zero_sub,sum_neg_distrib]
    exact neg_nonneg.mpr (e.trans he)
  have step (k : ℕ) : 0 ≤ gap w S u k * logChange w S u x (k+1) := by
    by_cases he : k+1 = r
    · rw [he]
      apply mul_nonneg _ hl
      simp [gap,u,h.terms,show k < r by omega,show ¬ k+1 < r by omega]
    have h0 : gap w S u k = 0 := by
      simp only [gap,u,h.terms]
      split_ifs <;> first | omega | exact sub_self _
    rw [h0,zero_mul]
  have he := sub_nonneg.mp ((sum_nonneg (fun i _ ↦ step i)).trans
    (gap_change h.valid hu hx))
  unfold x u at he
  rw [h.unit_price,scaled_trial _ _ _ hn,le_div_iff₀ hn,mul_comm] at he
  exact he

theorem Balanced.reading (h : Balanced w S r) :
    midpointValue w S = Real.sqrt (S.card*r) := by
  have hn : (0:ℝ) < S.card := Nat.cast_pos.mpr (h.pos.trans_le h.size)
  have e : Reads w S (simplex S) ((S.card:ℝ)*r) := by
    apply IsLeast.isGLB
    constructor
    · refine ⟨fun _ ↦ (S.card:ℝ)⁻¹,⟨fun _ _ ↦ inv_pos.mpr hn,
        by simp [nsmul_eq_mul,hn.ne']⟩,?_⟩
      simpa only [mul_one,h.unit_price,div_inv_eq_mul,mul_comm] using
        scaled_trial w S (fun _ ↦ 1) (inv_pos.mpr hn)
    rintro _ ⟨d,hd,rfl⟩
    exact h.optimal d hd
  exact congrArg Real.sqrt ((infimum_reads h.valid (card_pos.mp (h.pos.trans_le h.size))).unique e)

end DegreeInvariants.Chamber
