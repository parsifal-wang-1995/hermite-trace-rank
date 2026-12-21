module

public import DegreeInvariants.RankCertificate

/-!
# A certificate with finite checks only

We prove the greedy statement from symmetric exchange by maximizing
one linear functional. Thus every remaining premise of the certificate
is a test on finitely many entries of the supplied table and vector.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Restriction
open Finset

variable {J : Type*} [DecidableEq J] {S A B : Finset J}
variable {w : Finset J → ℝ} {z : J → ℝ}

def Exchange (w : Finset J → ℝ) (S : Finset J) (z : J → ℝ) : Prop :=
  ∀ k ∈ range S.card, 0 < gap w S z k →
    ∀ A B, Active w S z (k+1) A → Active w S z (k+1) B →
    ∀ i ∈ B \ A, ∃ j ∈ A \ B,
      Active w S z (k+1) (insert i (A.erase j)) ∧
      Active w S z (k+1) (insert j (B.erase i))

private theorem improve {f : J → ℝ} {c : ℝ} {k : ℕ}
    (ha : Active w S z (k+1) A) (hb : Active w S z (k+1) B)
    (hex : Exchange w S z) (hk : k ∈ range S.card) (hg : 0 < gap w S z k)
    (hmax : ∀ T, Active w S z (k+1) T → ∑ i ∈ T, f i ≤ ∑ i ∈ A, f i)
    (h : ¬ high S f c ∩ B ⊆ A) :
    ∃ B', Active w S z (k+1) B' ∧ (B' \ A) ⊂ (B \ A) ∧
      (high S f c ∩ B').card = (high S f c ∩ B).card := by
  obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp h
  obtain ⟨hit,hib⟩ := mem_inter.mp hi
  obtain ⟨j,hj,ha',hb'⟩ := hex k hk hg A B ha hb i (mem_sdiff.mpr ⟨hib,hni⟩)
  obtain ⟨hja,hnj⟩ := mem_sdiff.mp hj
  have hsum := hmax _ ha'
  rw [sum_insert (fun he => hni (erase_subset _ _ he)),← add_sum_erase A f hja] at hsum
  have hjt : j ∈ high S f c := mem_filter.mpr
    ⟨(mem_powersetCard.mp ha.1).1 hja, (mem_filter.mp hit).2.trans
      (le_of_add_le_add_right hsum)⟩
  refine ⟨_,hb',?_,?_⟩
  · rw [insert_sdiff_of_mem _ hja]
    have he : B.erase i \ A = (B \ A).erase i := by ext; simp; tauto
    rw [he]
    exact erase_ssubset (mem_sdiff.mpr ⟨hib,hni⟩)
  · rw [inter_insert_of_mem hjt,card_insert_of_notMem (fun h' =>
      hnj (erase_subset _ _ (mem_inter.mp h').2)),inter_comm _ (B.erase i),
      erase_inter,inter_comm B,card_erase_add_one hi]

theorem greedy_of_exchange (hex : Exchange w S z) : Greedy w S z := by
  classical
  intro k hk hg f
  have hc : k+1 ≤ S.card := mem_range.mp hk
  let U := (S.powersetCard (k+1)).filter (Active w S z (k+1))
  obtain ⟨B,hB,hb⟩ := level_attained w z hc
  have hu : U.Nonempty := ⟨B,mem_filter.mpr ⟨hB,hB,hb⟩⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image U (fun T => ∑ i ∈ T, f i) hu
  have ha := (mem_filter.mp hA).2
  have hmax (T : Finset J) (ht : Active w S z (k+1) T) :
      ∑ i ∈ T, f i ≤ ∑ i ∈ A, f i := hm T (mem_filter.mpr ⟨ht.1,ht⟩)
  refine ⟨A,ha,?_⟩
  intro T ht c
  have aux (n : ℕ) : ∀ R, Active w S z (k+1) R → (R \ A).card ≤ n →
      (high S f c ∩ R).card ≤ (high S f c ∩ A).card := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro R hr hn
      by_cases h : high S f c ∩ R ⊆ A
      · exact card_le_card (subset_inter inter_subset_left h)
      obtain ⟨R',hr',hsub,he⟩ := improve ha hr hex hk hg hmax h
      rw [← he]
      exact ih _ ((card_lt_card hsub).trans_le hn) _ hr' le_rfl
  exact aux _ T ht le_rfl

/-- Each assumption about the price z is a finite test. -/
theorem finite_certificate (hw : Valid w) (hs : S.Nonempty) (hz : Positive S z)
    (hex : Exchange w S z) (hc : Covers w S z)
    (hbal : trial w S z = ∑ i ∈ S, z i)
    (hsort : ∀ k ∈ range S.card, 0 ≤ gap w S z k) :
    Reads w S (simplex S) ((∑ i ∈ S, z i)^2) :=
  rank_certificate hw hs hz (greedy_of_exchange hex) hc hbal hsort

end DegreeInvariants.Restriction
