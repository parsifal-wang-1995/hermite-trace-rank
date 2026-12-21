module

public import DegreeInvariants.RationalPencils
public import DegreeInvariants.RankFlats
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-!
# Flats and simplicity of a rational plane configuration
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reciprocal
open Genus Finset Submodule

abbrev Vector := Fin 3 → ℚ

variable {E : Type} [DecidableEq E] {v : E → Vector} {S : Finset E} {x : E}

abbrev space (v : E → Vector) (S : Finset E) := span ℚ (v '' (S : Set E))

theorem rational_axioms (v : E → Vector) : RankAxioms (rationalRank v) := by
  refine ⟨Nat.eq_zero_of_le_zero ((rationalRank_bound v ∅).trans (min_le_left _ _)),
    fun A ↦ (rationalRank_bound v A).trans (min_le_left _ _),rationalRank_mono v,?_⟩
  intro A B
  unfold rationalRank
  rw [coe_union,Set.image_union,span_union,coe_inter]
  refine le_trans (Nat.add_le_add_left ?_ _) (finrank_sup_add_finrank_inf_eq _ _).le
  exact finrank_mono (le_inf (span_mono (Set.image_mono Set.inter_subset_left))
    (span_mono (Set.image_mono Set.inter_subset_right)))

omit [DecidableEq E] in
theorem vector_mem (hx : x ∈ S) : v x ∈ space v S :=
  subset_span (Set.mem_image_of_mem _ hx)

theorem flat_of_spanned (h : Flat (rationalRank v) S) (hx : v x ∈ space v S) : x ∈ S := by
  by_contra hn
  apply (h x hn).not_ge
  unfold rationalRank
  rw [coe_insert,Set.image_insert_eq,span_insert,sup_eq_right.mpr
    ((span_singleton_le_iff_mem _ _).mpr hx)]

omit [DecidableEq E] in
theorem single_rank (hx : v x ≠ 0) : rationalRank v {x} = 1 := by
  rw [rationalRank,coe_singleton,Set.image_singleton,finrank_span_singleton hx]

def SimpleColumns (v : E → Vector) : Prop :=
  (∀ x, v x ≠ 0) ∧ ∀ x y, ∀ c : ℚ, c • v x = v y → x = y

omit [DecidableEq E] in
theorem simple_lower (hv : SimpleColumns v) (S : Finset E) :
    min S.card 2 ≤ rationalRank v S := by
  by_cases hs : S.card ≤ 1
  · rcases (show S.card = 0 ∨ S.card = 1 by omega) with he|he
    · simp [he]
    obtain ⟨x,rfl⟩ := card_eq_one.mp he
    simp [single_rank (hv.1 x)]
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (lt_of_not_ge hs)
  have h₁ : span ℚ {v x} < space v S := by
    refine lt_of_le_not_ge ((span_singleton_le_iff_mem _ _).mpr (vector_mem hx)) ?_
    intro he
    obtain ⟨c,hc⟩ := mem_span_singleton.mp (he (vector_mem hy))
    exact hne (hv.2 _ _ c hc)
  have hh := finrank_lt_finrank_of_lt h₁
  rw [finrank_span_singleton (hv.1 x)] at hh
  exact (min_le_right _ _).trans hh

omit [DecidableEq E] in
theorem rational_map (v : E → Vector) (p : Equiv.Perm E) (S : Finset E) :
    rationalRank (v ∘ p) S = rationalRank v (p.finsetCongr S) := by
  rw [rationalRank,rationalRank,Equiv.finsetCongr_apply,coe_map,Set.image_image]
  rfl

omit [DecidableEq E] in
theorem rational_change {p : Equiv.Perm E} {l : Vector ≃ₗ[ℚ] Vector}
    (h : ∀ x, l (v x) = v (p x)) (S : Finset E) :
    rationalRank v S = rationalRank v (p.finsetCongr S) := by
  rw [← rational_map,rationalRank,← l.finrank_map_eq,map_span,Set.image_image,rationalRank]
  have hf : (fun x ↦ l.toLinearMap (v x)) = v ∘ p := funext h
  rw [hf]

end DegreeInvariants.Reciprocal
