module

public import DegreeInvariants.MomentCancellation

/-!
# A sharp statistical interpretation of the overlap hierarchy

At level k all lower moments of the full-rank normalized linear
likelihood degree agree. At level k+1 the sums can differ by exactly
(-1)^(k+1) (k+1)! on rational planes. More generally, any additive
subset query has an exact discrepancy given by two triple weights.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Genus Finset

variable {L : Type} [Fintype L] [DecidableEq L] {d : ℕ}

theorem entries_active (w : Weight) (s : Bool) (F : Finset L) (h : parity F = s) :
    entries d w s F = (∏ _e ∈ univ \ F, w 3 2) * ∏ _e ∈ F, w 3 3 := by
  unfold entries
  rw [← prod_sdiff (subset_univ F)]
  congr 1
  · exact prod_congr rfl fun _ he ↦ by rw [rank_of_hit (hit_line.mpr ⟨h,(mem_sdiff.mp he).2⟩)]
  exact prod_congr rfl fun e he ↦ by
    rw [rank_of_miss (by simp [he]),line_card,min_self]

theorem entries_other (w : Weight) (s : Bool) (F : Finset L) (h : parity F ≠ s) :
    entries d w s F = w 3 3 ^ Fintype.card L := by
  have he (e : L) : rank s (line d F e) = 3 := by
    rw [rank_of_miss (by simp [h]),line_card,min_self]
  simp [entries,he,prod_const]

theorem signed_entries (d : ℕ) (w : Weight) (F : Finset L) :
    entries d w false F - entries d w true F =
      (-1:ℤ)^F.card * (∏ _e ∈ univ \ F, w 3 2) * (∏ _e ∈ F, w 3 3) -
      (-1:ℤ)^F.card * (∏ _e ∈ univ \ F, w 3 3) * (∏ _e ∈ F, w 3 3) := by
  have hc : (∏ _e ∈ univ \ F, w 3 3) * (∏ _e ∈ F, w 3 3) = w 3 3 ^ Fintype.card L := by
    rw [prod_sdiff (subset_univ F),prod_const,card_univ]
  rw [mul_assoc,mul_assoc,hc,neg_one_pow_eq_ite]
  simp only [Nat.even_iff]
  cases h : parity F with
  | false =>
    rw [entries_active _ _ _ h,entries_other _ _ _ (by simp [h])]
    have hn : F.card % 2 = 0 := by simp [parity] at h; omega
    simp only [hn,ite_true,one_mul]
  | true =>
    rw [entries_other _ _ _ (by simp [h]),entries_active _ _ _ h]
    have hn : F.card % 2 = 1 := by simpa [parity] using h
    simp [hn]
    ring

theorem weight_gap [Nonempty L] (d : ℕ) (w : Weight) :
    moment (Fintype.card L) (width L) w (rank (L := L) (d := d) false) -
    moment (Fintype.card L) (width L) w (rank (L := L) (d := d) true) =
      (Fintype.card L).factorial * (w 3 2 - w 3 3) ^ Fintype.card L := by
  rw [cost_difference]
  simp only [signed_entries,sum_sub_distrib]
  have hp (x : ℤ) := prod_sub (fun _ : L ↦ x) (fun _ ↦ w 3 3) univ
  simp only [powerset_univ,prod_const,card_univ] at hp
  simp only [prod_const,← hp,sub_self,zero_pow Fintype.card_pos.ne',sub_zero]

theorem moment_gap (hl : 2 ≤ Fintype.card L) (d : ℕ) :
    fullMoment (Fintype.card L) (width L) (rank (L := L) (d := d) false) -
    fullMoment (Fintype.card L) (width L) (rank (L := L) (d := d) true) =
      ((Fintype.card L).factorial : ℤ) * (-1:ℤ) ^ Fintype.card L := by
  let _ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  rw [full_eq (rank_axioms _) (by omega),full_eq (rank_axioms _) (by omega),
    full_rank hl,full_rank hl,weight_gap]
  have hc : spanning 3 3 2 - spanning 3 3 3 = -1 := by decide
  rw [hc]

/-- Arbitrarily large simple connected sparse paving matroids given
by explicit rational vectors. There is no conditioning hypothesis on
rank tables or on the existence of a placed functional. -/
theorem sharp_moments (k : ℕ) (hk : 0 < k) (d : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (u v : P → Fin 3 → ℚ),
      d < Fintype.card P ∧ Plane (rationalRank u) ∧ Plane (rationalRank v) ∧
      integral (Fin k) (Fintype.card P) 3 (rationalRank u) =
        integral (Fin k) (Fintype.card P) 3 (rationalRank v) ∧
      fullMoment (k+1) (2*(k+1)+1) (rationalRank u) -
        fullMoment (k+1) (2*(k+1)+1) (rationalRank v) =
          ((k+1).factorial : ℤ) * (-1:ℤ)^(k+1) := by
  let L := Fin (k+1)
  have hl : 2 ≤ Fintype.card L := by simp [L]; omega
  obtain ⟨u,hu⟩ := rational_representation false d L
  obtain ⟨v,hv⟩ := rational_representation true d L
  refine ⟨Ground L d,inferInstance,inferInstance,u,v,lt_trans (by omega) (many_points hl d),?_⟩
  rw [hu,hv]
  have h (s : Bool) (A : Finset (Ground L d)) : rank s A ≤ 3 :=
    (rank_bounds s A).2.trans (min_le_right _ _)
  refine ⟨plane hl d false,plane hl d true,
    (integral_iff (h false) (h true)).mpr (poly_iff.mpr (lower d (by simp [L]))),?_⟩
  simpa only [width,L,Fintype.card_fin] using moment_gap hl d

end DegreeInvariants.Overlap
