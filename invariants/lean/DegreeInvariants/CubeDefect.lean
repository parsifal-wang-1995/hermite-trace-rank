module

public import DegreeInvariants.CubeMoments

/-!
# Recovering one rank from one integer

In a four-column restriction, only degrees zero and one can contribute
to the length. Thus equality of lengths on four labels gives equality
of ranks in degree one.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Collision
open Matrix Finset

variable {I E J : Type} [DecidableEq I] (K : Type) [Field K] [Fintype J]

theorem full_iff (f : E → Finset I) (c : J → E) (j : ℕ) :
    hilbert K f c j = Fintype.card J ↔
    ∀ w : J → K, (∀ t, ∑ b, w b * forms K f c j t b = 0) → ∀ b, w b = 0 := by
  have h : hilbert K f c j = Fintype.card J ↔ LinearIndependent K (forms K f c j).col := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,finrank_span_range_col,hilbert,eq_comm]
  rw [h,Fintype.linearIndependent_iff]
  simp only [funext_iff,Finset.sum_apply,Pi.smul_apply,col_apply,smul_eq_mul,Pi.zero_apply]

theorem interpolates [CharZero K] (f : E ≃ Finset I) {c : J → E} (hc : Function.Injective c)
    {j : ℕ} (hj : Fintype.card J < 2^(j+1)) :
    hilbert K (chart f) c j = Fintype.card J := by
  classical
  apply (full_iff K _ _ _).mpr
  intro w h a
  by_contra ha
  let S := univ.filter fun b ↦ w b ≠ 0
  have hs : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hw : ∀ b ∈ S, w b ≠ 0 := fun _ hb ↦ (mem_filter.mp hb).2
  have hv : Vanish f c S w j := by
    intro t
    refine Eq.trans (sum_subset (subset_univ S) fun b hb hn ↦ ?_) (h t)
    rw [show w b = 0 by by_contra ne; exact hn (mem_filter.mpr ⟨hb,ne⟩),zero_mul]
  exact hj.not_ge ((moment_support hc hs hw hv).trans (card_le_univ _))

variable [Fintype I]

def defect (f : E ≃ Finset I) (c : J → E) :=
  ∑ j ∈ range (Fintype.card I + 1), (Fintype.card J - hilbert K (chart f) c j)

omit [Fintype J] [Fintype I] in
theorem degree_zero (f g : E ≃ Finset I) (c : J → E) :
    hilbert K (chart f) c 0 = hilbert K (chart g) c 0 := by
  have e : forms K (chart f) c 0 = forms K (chart g) c 0 := by
    ext
    simp [forms]
  rw [hilbert,hilbert,e]

theorem four_sum [CharZero K] (hn : 1 ≤ Fintype.card I)
    (f : E ≃ Finset I) {c : Fin 4 → E} (hc : Function.Injective c) :
    defect K f c = 4 - hilbert K (chart f) c 1 + (4 - hilbert K (chart f) c 0) := by
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card I ≠ 0 by omega)
  rw [defect,he,sum_range_succ',sum_range_succ']
  have h : ∀ j : ℕ, hilbert K (chart f) c (j+1+1) = 4 := by
    intro j
    exact (interpolates K f hc ((show Fintype.card (Fin 4) < 2^3 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))).trans (Fintype.card_fin _)
  simp [h]

theorem four_rank [CharZero K] (hn : 1 ≤ Fintype.card I) {f g : E ≃ Finset I}
    {c : Fin 4 → E} (hc : Function.Injective c) (h : defect K f c = defect K g c) :
    hilbert K (chart f) c 1 = hilbert K (chart g) c 1 := by
  rw [four_sum K hn f hc,four_sum K hn g hc,degree_zero K f g] at h
  have bound (z : E ≃ Finset I) : hilbert K (chart z) c 1 ≤ 4 :=
    (forms K (chart z) c 1).rank_le_card_width.trans_eq (Fintype.card_fin _)
  have := bound f
  have := bound g
  omega

end DegreeInvariants.Collision
