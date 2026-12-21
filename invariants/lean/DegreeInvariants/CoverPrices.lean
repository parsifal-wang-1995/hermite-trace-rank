module

public import DegreeInvariants.ChamberDegree

/-!
# Lower certificates for weighted affine covers

Every nonnegative price assignment dominated by the cost of each
permitted affine subspace certifies a lower bound. Integrality of
the covering polytope is neither assumed nor needed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset

variable {E H : Type} [DecidableEq E] [AddCommGroup H] [Module Bit H] [Fintype H]
  {h : E → H} {S : Finset E}

def DualBound (h : E → H) (S : Finset E) (x : E → ℕ) :=
  ∀ A : Finset E, Flat h A → A ⊆ S → ∑ i ∈ A, x i ≤ cost H A

theorem DualBound.lower {x : E → ℕ} (hw : DualBound h S x) :
    ∑ i ∈ S, x i ≤ minimum h S := by
  have aux (L : List (Finset E)) (U : Finset E)
      (hl : ∀ A ∈ L, Flat h A ∧ A ⊆ S)
      (hU : ∀ i ∈ U, ∃ A ∈ L, i ∈ A) : ∑ i ∈ U, x i ≤ bill H L := by
    induction L generalizing U with
    | nil =>
      have e : U = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ by simpa using hU i hi
      simp [e]
    | cons A L ih =>
      have ha := hl A (by simp)
      have hb := ih (U \ A) (fun B hb ↦ hl B (List.mem_cons_of_mem A hb)) (by
        intro i hi
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
        obtain ⟨B,hb,hm⟩ := hU i h₁
        exact ⟨B,(List.mem_cons.mp hb).resolve_left (fun e ↦ h₂ (e ▸ hm)),hm⟩)
      calc
        (∑ i ∈ U, x i) = (∑ i ∈ U ∩ A, x i) + ∑ i ∈ U \ A, x i :=
          (sum_inter_add_sum_sdiff _ _ _).symm
        _ ≤ (∑ i ∈ A, x i) + bill H L :=
          Nat.add_le_add (sum_le_sum_of_subset inter_subset_right) hb
        _ ≤ cost H A + bill H L := Nat.add_le_add_right (hw A ha.1 ha.2) _
        _ = _ := by simp [bill]
  obtain ⟨L,hL,e⟩ := attained h S
  exact (aux L S hL.legal hL.all).trans e

theorem price_exact {x : E → ℕ} {L : List (Finset E)} (hw : DualBound h S x)
    (hc : Covers h S L) (eq : ∑ i ∈ S, x i = bill H L) :
    minimum h S = bill H L := by
  exact le_antisymm (minimum_le ⟨L,hc,le_rfl⟩) (eq.symm.trans_le hw.lower)

end DegreeInvariants.Chamber
