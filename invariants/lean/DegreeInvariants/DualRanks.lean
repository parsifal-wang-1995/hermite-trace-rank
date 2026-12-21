module

public import DegreeInvariants.RankFlats
public import Mathlib.Data.Finset.Card

/-!
# Finite rank duality and extension inside a given spanning set

The only matroid hypotheses are empty rank, the cardinality bound,
monotonicity, and submodularity, as in Genus.Pencils.
-/

@[expose] public section
namespace DegreeInvariants.Reconstruction
open Finset Genus Reciprocal

variable {E : Type} [DecidableEq E] {r : Finset E → ℕ} {A B X : Finset E}

theorem add_le (hr : RankAxioms r) (A B : Finset E) :
    r (A ∪ B) ≤ A.card + r B := by
  have := hr.submodular A B
  have := hr.size A
  omega

theorem diff_le (hr : RankAxioms r) (h : A ⊆ B) :
    r B + A.card ≤ r A + B.card := by
  have he := add_le hr (B \ A) A
  rw [sdiff_union_of_subset h,card_sdiff_of_subset h] at he
  have := card_le_card h
  omega

def Indep (r : Finset E → ℕ) (A : Finset E) := r A = A.card

theorem indep_sub (hr : RankAxioms r) (h : Indep r B) (hsub : A ⊆ B) : Indep r A := by
  have := diff_le hr hsub
  have := hr.size A
  unfold Indep at *
  omega

theorem rank_le_covered (hr : RankAxioms r)
    (h : ∀ e ∈ A, r (insert e B) = r B) : r A ≤ r B := by
  suffices r (A ∪ B) = r B from (hr.mono subset_union_left).trans_eq this
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e S _ ih =>
    rw [insert_union,dependent_mono hr (h e (mem_insert_self _ _)) subset_union_right]
    exact ih (fun f hf ↦ h f (mem_insert_of_mem hf))

theorem zero_iff (hr : RankAxioms r) :
    r A = 0 ↔ ∀ e ∈ A, r {e} = 0 := by
  refine ⟨fun e x hx ↦ Nat.eq_zero_of_le_zero ((hr.mono (singleton_subset_iff.mpr hx)).trans_eq e),
    fun h ↦ ?_⟩
  have he := rank_le_covered (A := A) (B := ∅) hr (fun e he ↦ by
    rw [hr.empty]; exact h e he)
  exact Nat.eq_zero_of_le_zero (he.trans_eq hr.empty)

variable [Fintype E]

def dual (r : Finset E → ℕ) (A : Finset E) := A.card + r Aᶜ - r univ

theorem dual_add (hr : RankAxioms r) (A : Finset E) :
    dual r A + r univ = A.card + r Aᶜ := by
  have h := add_le hr A Aᶜ
  rw [union_compl] at h
  exact Nat.sub_add_cancel h

theorem dual_axioms (hr : RankAxioms r) : RankAxioms (dual r) := by
  refine ⟨by simp [dual],?_,?_,?_⟩
  · intro S
    have := hr.mono (subset_univ Sᶜ)
    have := dual_add hr S
    omega
  · intro S T hst
    have hd := diff_le hr (compl_le_compl hst : Tᶜ ⊆ Sᶜ)
    rw [card_compl,card_compl] at hd
    have := (card_le_univ S)
    have := (card_le_univ T)
    have := dual_add hr S
    have := dual_add hr T
    omega
  intro S T
  have h := hr.submodular Sᶜ Tᶜ
  rw [← compl_inter,← compl_union] at h
  have := card_union_add_card_inter S T
  have := dual_add hr S
  have := dual_add hr T
  have := dual_add hr (S ∪ T)
  have := dual_add hr (S ∩ T)
  omega

theorem dual_full (hr : RankAxioms r) :
    dual r univ = Fintype.card E - r univ := by simp [dual,hr.empty]

theorem involutive (hr : RankAxioms r) : dual (dual r) = r := by
  funext A
  have hh := dual_add (dual_axioms hr) A
  rw [dual_full hr] at hh
  have he := dual_add hr Aᶜ
  rw [compl_compl,card_compl] at he
  have := card_le_univ A
  have := hr.size univ
  rw [card_univ] at this
  omega

structure Basis (r : Finset E → ℕ) (A : Finset E) : Prop where
  indep : r A = A.card
  span : r A = r univ

def bases (r : Finset E → ℕ) := univ.filter (fun A ↦ r A = A.card ∧ r A = r univ)

omit [DecidableEq E] in
theorem mem_bases : A ∈ bases r ↔ Basis r A := by
  rw [bases, mem_filter, and_iff_right (mem_univ _)]
  exact ⟨fun h ↦ ⟨h.1,h.2⟩,fun h ↦ ⟨h.1,h.2⟩⟩

theorem Basis.dualize (hx : Basis r X) (hr : RankAxioms r) : Basis (dual r) Xᶜ := by
  have h := dual_add hr Xᶜ
  rw [compl_compl,card_compl] at h
  have := hx.indep
  have := hx.span
  constructor
  · rw [card_compl]
    omega
  rw [dual_full hr]
  omega

theorem bases_dual (hr : RankAxioms r) : (bases (dual r)).card = (bases r).card := by
  symm
  refine card_bij' (fun A _ ↦ Aᶜ) (fun A _ ↦ Aᶜ)
    (fun _ h ↦ mem_bases.mpr ((mem_bases.mp h).dualize hr)) ?_
    (fun A _ ↦ compl_compl A) (fun A _ ↦ compl_compl A)
  intro A h
  have e := (mem_bases.mp h).dualize (dual_axioms hr)
  rwa [involutive hr,← mem_bases] at e

theorem extend (hr : RankAxioms r) (ha : Indep r A) (hx : r X = r univ) :
    ∃ Y ∈ bases r, A ⊆ Y ∧ Y ⊆ A ∪ X := by
  let T := univ.filter fun Y ↦ r Y = Y.card ∧ A ⊆ Y ∧ Y ⊆ A ∪ X
  have h : A ∈ T := mem_filter.mpr ⟨mem_univ _,ha,subset_rfl,subset_union_left⟩
  obtain ⟨Y,hy,hmax⟩ := T.exists_max_image card ⟨A,h⟩
  obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hy
  refine ⟨Y,mem_bases.mpr ⟨h₁,le_antisymm (hr.mono (subset_univ _)) ?_⟩,h₂,h₃⟩
  rw [← hx]
  apply rank_le_covered hr
  intro e he
  by_cases he' : e ∈ Y
  · simp [insert_eq_of_mem he']
  have hu := hr.mono (subset_insert e Y)
  by_contra hn
  have hc := card_insert_of_notMem he'
  have := hr.size (insert e Y)
  have ht : insert e Y ∈ T := mem_filter.mpr ⟨mem_univ _,by omega,
    h₂.trans (subset_insert _ _),insert_subset (mem_union_right A he) h₃⟩
  have := hmax _ ht
  omega

theorem has_basis (hr : RankAxioms r) : (bases r).Nonempty := by
  obtain ⟨X,hX,_⟩ := extend (A := ∅) (X := univ) hr (by simp [Indep,hr.empty]) rfl
  exact ⟨X,hX⟩

theorem exchange_code (hr : RankAxioms r) (hx : Basis r X) (ha : Indep r A)
    (ho : A ⊆ Xᶜ) : ∃ Y : ↥(bases r), Y.val \ X = A := by
  obtain ⟨Y,hy,h₁,h₂⟩ := extend hr ha hx.span
  refine ⟨⟨Y,hy⟩,?_⟩
  ext i
  rw [mem_sdiff]
  have hi : i ∈ Y → i ∈ A ∨ i ∈ X := fun h ↦ mem_union.mp (h₂ h)
  have hu : i ∈ A → i ∉ X := fun h ↦ mem_compl.mp (ho h)
  exact ⟨fun h ↦ (hi h.1).resolve_right h.2,fun h ↦ ⟨h₁ h,hu h⟩⟩

end DegreeInvariants.Reconstruction
