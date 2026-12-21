module

public import DegreeInvariants.FrameIso
public import DegreeInvariants.Distribution

/-!
# Marker frequencies and joint marginals from tuple matching
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Finset Genus

variable {H E F I J : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq H]
    {r₀ : Finset H → ℕ} {M₀ : Frame H I J}
    {r : Finset E → ℕ} {s : Finset F → ℕ}

open Classical in
def candidates (r₀ : Finset H → ℕ) (M₀ : Frame H I J) (r : Finset E → ℕ) :=
  univ.filter fun M : Frame E I J ↦ Align r₀ r M₀ M

theorem candidate_iff {M : Frame E I J} :
    M ∈ candidates r₀ M₀ r ↔ Align r₀ r M₀ M := by
  classical
  simp [candidates]

abbrev queries (q : List (Probe I J × ℕ)) (i : Fin q.length) : Probe I J :=
  (q.get i).1

open Classical in
theorem marginal_le
    (hg : ∀ M, Align r₀ r M₀ M → Good r M) (hh : ∀ N, Align r₀ s M₀ N → Good s N)
    (q : List (Probe I J × ℕ)) (h : Match (Slots I J ⊕ Fin q.length) r s) :
    ((candidates r₀ M₀ r).filter fun M ↦ Marginal.Hit (grid r M) q).card ≤
      ((candidates r₀ M₀ s).filter fun N ↦ Marginal.Hit (grid s N) q).card := by
  obtain ⟨e,he⟩ := h
  let send (M : Frame E I J) : Frame F I J := e (withTests M (queries q)) ∘ Sum.inl
  have ha (M : Frame E I J) : Align r s M (send M) :=
    (he (withTests M (queries q))).part Sum.inl
  have hb (M : Frame E I J) (hM : Align r₀ r M₀ M) :=
    prep_test (hg M hM) (hh (send M) (hM.trans (ha M))) (queries q) (he _)
  refine card_le_card_of_injOn send ?_ ?_
  · intro M hM
    obtain ⟨hM₀,hq⟩ := mem_filter.mp hM
    have h' := candidate_iff.mp hM₀
    refine mem_filter.mpr ⟨candidate_iff.mpr (h'.trans (ha M)),?_⟩
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    exact ((hb M h').2 i).symm.trans (hq _ hv)
  intro M hM N hN heq
  have hm := candidate_iff.mp (mem_filter.mp hM).1
  have hn := candidate_iff.mp (mem_filter.mp hN).1
  have eq : e (withTests M (queries q)) = e (withTests N (queries q)) :=
    (hb M hm).1.trans ((congrArg (fun A ↦ withTests A (queries q)) heq).trans (hb N hn).1.symm)
  funext i
  exact congrFun (e.injective eq) (.inl i)

theorem table_count (hr : RankAxioms r) (hs : RankAxioms s)
    {M : Frame E I J} (hm : Good r M) (ht : Transfer r s) (hn : Fintype.card E = Fintype.card F)
    (hfull : r univ = s univ) (nb : (bases r).card = (bases s).card)
    {k : ℕ} (hbound : 2 * (bases r).card^(Fintype.card I+Fintype.card J+1) ≤ 2^k)
    (h : ∀ q : List (Probe I J × ℕ), q.length ≤ k → Match (Slots I J ⊕ Fin q.length) r s) :
    Isomorphic r s := by
  classical
  let T := possible I J r ∪ possible I J s
  have he : T.card ≤ 2^k := by
    apply (card_union_le _ _).trans
    have h₁ := possible_bound I J hr
    have h₂ := possible_bound I J hs
    rw [← nb] at h₂
    rw [two_mul] at hbound
    exact (Nat.add_le_add h₁ h₂).trans hbound
  have hg (A) (hA : Align r r M A) := move_same hr hm hA
  have hh (A) (hA : Align r s M A) := move_good hr hs ht hn hfull hm hA
  have ha : M ∈ candidates r M r := candidate_iff.mpr
    ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩
  obtain ⟨N,hN,heq⟩ := Marginal.shared (candidates r M r) (candidates r M s)
    (grid r) (grid s) T
    (fun A hA ↦ mem_union_left _ (possible_mem hr (hg A (candidate_iff.mp hA))))
    (fun A hA ↦ mem_union_right _ (possible_mem hs (hh A (candidate_iff.mp hA))))
    he (fun q hq ↦ le_antisymm (marginal_le hg hh q (h q hq))
      (marginal_le hh hg q (h q hq).symm)) ha
  exact tables_iso hr hs hm (hh _ (candidate_iff.mp hN)) (candidate_iff.mp hN) hn heq

end DegreeInvariants.Reconstruction
