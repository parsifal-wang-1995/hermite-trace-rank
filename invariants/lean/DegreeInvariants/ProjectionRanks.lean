module

public import DegreeInvariants.TightSupports
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank condition for projected sparse systems

Take the spans of the exponent differences over the rationals.
The two numerical hypotheses are the independent-set inequalities
for positive mixed volume and the dimension of the whole torus.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Projected
open Finset Module Submodule

variable {E J : Type} [DecidableEq E] [Fintype E] {K V : Type}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

structure PositiveTuple (L : E → Submodule K V) : Prop where
  lower : ∀ I : Finset E, I.card ≤ finrank K ↥(I.sup L)
  total : finrank K V = Fintype.card E

namespace PositiveTuple

variable {L : E → Submodule K V} (p : PositiveTuple L)

def augmented (p : PositiveTuple L) (W : Submodule K V) : CoverRank E where
  cost I := finrank K (I.sup L ⊔ W : Submodule K V)
  lower I := (p.lower I).trans (finrank_mono le_sup_left)
  sub I J := by
    rw [sup_union,← finrank_sup_add_finrank_inf_eq (I.sup L ⊔ W) (J.sup L ⊔ W),sup_sup_sup_comm (I.sup L) W,
      sup_idem]
    apply Nat.add_le_add_left
    apply finrank_mono
    exact le_inf (sup_le_sup (Finset.sup_mono inter_subset_left) le_rfl)
      (sup_le_sup (Finset.sup_mono inter_subset_right) le_rfl)
  exists_eq := by
    refine ⟨univ,Nat.le_antisymm ?_ ((p.lower _).trans (finrank_mono le_sup_left))⟩
    rw [card_univ,← p.total]
    exact Submodule.finrank_le _

theorem tight_iff (W : Submodule K V) (I : Finset E) :
    (p.augmented W).Tight I ↔ finrank K ↥(I.sup L) = I.card ∧ W ≤ I.sup L := by
  change finrank K (I.sup L ⊔ W : Submodule K V) = I.card ↔ _
  constructor
  · intro h
    have he : I.sup L = I.sup L ⊔ W :=
      eq_of_le_of_finrank_le le_sup_left (h.le.trans (p.lower I))
    rw [← he] at h
    exact ⟨h,le_sup_right.trans_eq he.symm⟩
  rintro ⟨h,hw⟩
  rwa [sup_eq_left.mpr hw]

theorem support_family (W : J → Submodule K V) :
    CoverRank.Family (p.augmented ⊥) (fun j ↦ p.augmented (W j)) where
  empty := by simp [p.tight_iff]
  forget j I h := (p.tight_iff _ _).mpr ⟨((p.tight_iff _ _).mp h).1,bot_le⟩
  extend j I U h ha hb := (p.tight_iff _ _).mpr
    ⟨((p.tight_iff _ _).mp hb).1, ((p.tight_iff _ _).mp ha).2.trans (Finset.sup_mono h)⟩

theorem least_joint (W : J → Submodule K V) (S : Finset J) :
    (p.augmented (S.sup W)).least =
      S.biUnion fun j ↦ (p.augmented (W j)).least := by
  obtain ⟨hb,hc,hd⟩ := (p.support_family W).joint_minimum S
  apply Finset.Subset.antisymm
  · apply CoverRank.least_sub
    rw [p.tight_iff]
    exact ⟨((p.tight_iff _ _).mp hb).1,
      Finset.sup_le fun j hj ↦ ((p.tight_iff _ _).mp (hc j hj)).2⟩
  apply hd
  intro j hj
  have h := (p.tight_iff _ _).mp (p.augmented (S.sup W)).tight_least
  exact (p.tight_iff _ _).mpr ⟨h.1,(Finset.le_sup hj).trans h.2⟩

end PositiveTuple
end DegreeInvariants.Projected
