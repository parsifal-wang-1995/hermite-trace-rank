module

public import DegreeInvariants.CosetFibers
public import Mathlib.Data.Nat.Find

/-!
# Least tight supports and pair incidence

For a fixed lattice of observation exponents W, the cost of I
is rank(L_I + W), where L_I is the sum of the support lattices.
We isolate the numerical consequences of the geometric dimension
estimate for colliding roots. We also prove the union law.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Projected
open Finset

variable {E : Type} [DecidableEq E]

structure CoverRank (E : Type) [DecidableEq E] where
  cost : Finset E → ℕ
  lower : ∀ I, I.card ≤ cost I
  sub : ∀ I J, cost (I ∪ J) + cost (I ∩ J) ≤ cost I + cost J
  exists_eq : ∃ I, cost I = I.card

namespace CoverRank

variable (r : CoverRank E)

def Tight (I : Finset E) : Prop := r.cost I = I.card

theorem lattice {I J : Finset E} (hi : r.Tight I) (hj : r.Tight J) :
    r.Tight (I ∪ J) ∧ r.Tight (I ∩ J) := by
  have h₁ := r.lower (I ∪ J)
  have h₂ := r.lower (I ∩ J)
  have h₃ := r.sub I J
  have h₄ := card_union_add_card_inter I J
  unfold Tight at *
  omega

theorem minimum : ∃ I, r.Tight I ∧ ∀ J, r.Tight J → I ⊆ J := by
  classical
  have h : ∃ n, ∃ I, r.Tight I ∧ I.card = n := by
    obtain ⟨I,hI⟩ := r.exists_eq
    exact ⟨_,I,hI,rfl⟩
  obtain ⟨I,hI,hi⟩ := Nat.find_spec h
  refine ⟨I,hI,?_⟩
  intro J hJ
  have hmin : I.card ≤ (I ∩ J).card :=
    hi.le.trans (Nat.find_min' h ⟨_,(r.lattice hI hJ).2,rfl⟩)
  exact (eq_of_subset_of_card_le inter_subset_left hmin) ▸
    (show (I ∩ J) ⊆ J from inter_subset_right)

def least : Finset E := Classical.choose r.minimum

theorem tight_least : r.Tight r.least := (Classical.choose_spec r.minimum).1

theorem least_sub {I : Finset E} (h : r.Tight I) : r.least ⊆ I :=
  (Classical.choose_spec r.minimum).2 I h

/-- Geometric input: incidence with this row set has dimension at least the
coefficient-space dimension, hence cost I ≤ |I|. -/
theorem pair {I : Finset E} (h : r.cost I ≤ I.card) : r.least ⊆ I :=
  r.least_sub (Nat.le_antisymm h (r.lower I))

variable {J : Type}

structure Family (base : CoverRank E) (ranks : J → CoverRank E) : Prop where
  empty : base.Tight ∅
  forget : ∀ j I, (ranks j).Tight I → base.Tight I
  extend : ∀ j I K, I ⊆ K → (ranks j).Tight I → base.Tight K → (ranks j).Tight K

variable {base : CoverRank E} {ranks : J → CoverRank E}

def jointSupport (ranks : J → CoverRank E) (S : Finset J) :=
  S.biUnion fun j ↦ (ranks j).least

theorem Family.unions (h : Family base ranks) (S : Finset J) :
    base.Tight (jointSupport ranks S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [jointSupport] using h.empty
  | insert j S hj ih =>
    rw [jointSupport,biUnion_insert]
    exact (base.lattice (h.forget j _ (ranks j).tight_least) ih).1

theorem Family.joint_minimum (h : Family base ranks) (S : Finset J) :
    let I := jointSupport ranks S
    base.Tight I ∧ (∀ j ∈ S, (ranks j).Tight I) ∧
      ∀ K, (∀ j ∈ S, (ranks j).Tight K) → I ⊆ K := by
  refine ⟨h.unions S,?_,?_⟩
  · intro j hj
    exact h.extend j _ _ (subset_biUnion_of_mem _ hj) (ranks j).tight_least (h.unions S)
  intro K hk i hi
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hi
  exact (ranks j).least_sub (hk j hj) he

end CoverRank
end DegreeInvariants.Projected
