module

public import DegreeInvariants.RankFlats

/-!
# Choosing one rank drop in a prescribed set

Work on finite subsets with the rank axioms. Given a nonloop e, the cut
can be chosen to omit e while costing any other set at most one rank.
This gives the constructive step in the inverse from covariance orders.
-/

@[expose] public section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal

variable {E : Type} [DecidableEq E] {r : Finset E → ℕ}
  {U F S : Finset E} {e i : E}

/-- Flatness inside a restriction. -/
def Closed (r : Finset E → ℕ) (U F : Finset E) : Prop :=
  ∀ i ∈ U, i ∉ F → r F < r (insert i F)

theorem gain_inside (hr : RankAxioms r) (hf : Closed r U F) (hi : i ∈ U)
    (hn : i ∉ F) (hs : S ⊆ F) : r S < r (insert i S) := by
  by_contra! h
  exact (hf i hi hn).ne' (dependent_mono hr
    (le_antisymm h (hr.mono (subset_insert _ _))) hs)

theorem closed_step (hr : RankAxioms r) (hf : Closed r U F)
    (hs : S ⊆ U) (hn : ¬S ⊆ F) : r (S ∩ F) + 1 ≤ r S := by
  obtain ⟨i,hi,he⟩ := not_subset.mp hn
  exact Nat.succ_le_of_lt ((gain_inside hr hf (hs hi) he inter_subset_right).trans_le
    (hr.mono (insert_subset hi inter_subset_left)))

theorem closed_lt (hr : RankAxioms r) (hf : Closed r U F)
    (hsub : F ⊆ U) (he : e ∈ U) (hne : e ∉ F) : r F < r U :=
  (hf e he hne).trans_le (hr.mono (insert_subset he hsub))

theorem largest (hr : RankAxioms r) (hs : S ⊆ U) (hg : r S < r (insert e S)) :
    ∃ F, S ⊆ F ∧ F ⊆ U ∧ r F < r (insert e F) ∧ e ∉ F ∧ Closed r U F ∧ r U ≤ r F + 1 := by
  let C := U.powerset.filter fun F ↦ S ⊆ F ∧ r F < r (insert e F)
  have hc : C.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,subset_rfl,hg⟩⟩
  obtain ⟨F,hF,hmax⟩ := C.exists_max_image card hc
  obtain ⟨hUF,hSF,hFe⟩ := mem_filter.mp hF
  have hsub := mem_powerset.mp hUF
  have hn : e ∉ F := fun h ↦ hFe.ne (by rw [insert_eq_of_mem h])
  have halt (i) (hi : i ∈ U) (h : i ∉ F) : r (insert e (insert i F)) ≤ r (insert i F) := by
    by_contra! hlt
    have le := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hsub),
      hSF.trans (subset_insert _ _),hlt⟩)
    rw [card_insert_of_notMem h] at le
    omega
  have stop (i) (hi : i ∈ U) : r (insert i (insert e F)) = r (insert e F) := by
    by_cases h : i ∈ F
    · rw [insert_eq_of_mem (mem_insert_of_mem h)]
    have mx := halt i hi h
    rw [insert_comm] at mx
    have h₁ := hr.mono (insert_subset_insert i (subset_insert e F))
    have h₂ := hr.mono (subset_insert i (insert e F))
    have h₃ := gain_le hr i F
    omega
  refine ⟨F,hSF,hsub,hFe,hn,?_,?_⟩
  · intro i hi he
    have h := stop i hi
    rw [insert_comm] at h
    have ht := halt i hi he
    omega
  · have all (T : Finset E) (hT : T ⊆ U) : r (T ∪ insert e F) = r (insert e F) := by
      induction T using Finset.induction_on with
      | empty => rw [empty_union]
      | @insert i T hi ih =>
        rw [insert_union,dependent_mono hr (stop i (hT (mem_insert_self _ _)))
          subset_union_right,ih ((subset_insert _ _).trans hT)]
    exact (hr.mono (subset_union_left (s₁ := U) (s₂ := insert e F))).trans
      ((all U subset_rfl).le.trans (gain_le hr e F))

/-- The next hyperplane may be made to preserve all but at most one
rank of an arbitrary test set. No choice of a basis is required. -/
theorem cutting (hr : RankAxioms r) (hl : Loopless r) (hs : S ⊆ U) (he : e ∈ U) :
    ∃ F, F ⊆ U ∧ e ∉ F ∧ Closed r U F ∧ r F + 1 = r U ∧ r S ≤ r (S ∩ F) + 1 := by
  have hg : r ∅ < r (insert e ∅) := by
    change r ∅ < r {e}
    rw [hr.empty,hl]
    decide
  obtain ⟨T,_,ht,hgain,_,_,hb⟩ := largest hr (empty_subset S) hg
  obtain ⟨F,htf,hf,_,hef,hcl,hrf⟩ :=
    largest hr (ht.trans hs) hgain
  exact ⟨F,hf,hef,hcl,le_antisymm (closed_lt hr hcl hf he hef) hrf,
    hb.trans (Nat.add_le_add_right (hr.mono (subset_inter ht htf)) _)⟩

end DegreeInvariants.Morse
