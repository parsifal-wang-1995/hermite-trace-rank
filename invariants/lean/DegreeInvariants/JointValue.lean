module

public import DegreeInvariants.Matching
public import DegreeInvariants.ChainRecovery

/-!
# One three-site expression for the genus polynomial

A block of d columns for each input tuple records one size and one rank
in separate orders for every query slot. The expression starts at the
marked-origin formula of One flag apart. The equivalence allows different
ground types. Neither the rank nor the cardinality is supplied as side data.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset Reconstruction

variable {I E F : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {r : Finset E → ℕ} {s : Finset F → ℕ}

def observations (I : Type) [Fintype I] [DecidableEq I] (r : Finset E → ℕ) :
    Multiset (Profile I) :=
  (univ : Finset (I → Finset E)).val.map (data r)

def reindex (v : Profile I) : Chains.Jumps (Fintype.card (Slot I)) :=
  v ∘ (Fintype.equivFin (Slot I)).symm

omit [DecidableEq I] in
theorem reindex_injective : Function.Injective (reindex (I := I)) := by
  intro v w e
  funext i
  simpa [reindex] using congrFun e (Fintype.equivFin (Slot I) i)

def jointValue (I : Type) [Fintype I] [DecidableEq I] (d : ℕ)
    (r : Finset E → ℕ) : ℝ :=
  Chains.action d (2 * Fintype.card (Slot I) + d + 1)
    ((observations I r).map reindex)

theorem observations_iff :
    observations I r = observations I s ↔
      ∃ e : (I → Finset E) ≃ (I → Finset F), ∀ A, data r A = data s (e A) := by
  classical
  constructor
  · intro h
    apply fiber_equiv (data r) (data s)
    intro v
    have he := congrArg (Multiset.count v) h
    simpa only [observations,Multiset.count_map,eq_comm (a := v),card_def,filter_val] using he
  rintro ⟨e,he⟩
  apply Multiset.ext.mpr
  intro v
  simp only [observations,Multiset.count_map,← filter_val,← card_def,← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun A ↦ by rw [he A])

theorem joint_iff_observations (d : ℕ) :
    jointValue I d r = jointValue I d s ↔ observations I r = observations I s := by
  unfold jointValue
  exact ⟨fun h ↦ Multiset.map_injective reindex_injective
    (Chains.chain_recovery d (by omega) h), fun h ↦ by rw [h]⟩

/-- The exact midpoint scalar and the shifted integer multivariate
genus Tutte polynomial give the same equivalence relation. -/
theorem joint_iff_tutte [Nonempty I] (d : ℕ) (hr : RankAxioms r) (hs : RankAxioms s) :
    jointValue I d r = jointValue I d s ↔ tutte I r = tutte I s := by
  rw [joint_iff_observations,observations_iff]
  refine ⟨?_,fun h ↦ (full_match_of_tutte hr hs h).1⟩
  rintro ⟨e,he⟩
  have hm : Match I r s := ⟨e,fun A ↦ align_data (he A)⟩
  obtain ⟨A,_,ha⟩ := hm.covers univ
  obtain ⟨B,_,hb⟩ := hm.symm.covers univ
  have ht : r univ = s univ :=
    le_antisymm (ha.trans_le (hs.mono (subset_univ A))) (hb.trans_le (hr.mono (subset_univ B)))
  unfold tutte whitney
  rw [ht,Fintype.sum_equiv e _ (fun B ↦ MvPolynomial.monomial
    (exponents (s univ) (data s B)) (1 : ℤ)) (fun A ↦ by rw [he A])]

end DegreeInvariants.Genus
