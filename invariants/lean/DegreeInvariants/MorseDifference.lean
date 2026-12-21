module

public import DegreeInvariants.MorseCuts
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite differences behind the ordered flag formula

Differences on the complement of F invert upper summation over the
Boolean lattice. For a rank function the first difference is a binary
gain. All calculations include the empty ground set.
-/

@[expose] public section
namespace DegreeInvariants.Morse
open Finset

variable {E R : Type} [DecidableEq E] [CommRing R] {U F S : Finset E} {e : E}

/-- Alternating finite difference on the interval from F up to U. -/
def difference (f : Finset E → R) (U F : Finset E) :=
  ∑ T ∈ (U \ F).powerset, (-1 : R)^T.card * f (F ∪ T)

theorem difference_self (f : Finset E → R) (U : Finset E) : difference f U U = f U := by
  simp [difference]

theorem difference_zero (f : Finset E → R) (he : e ∉ U) (h : e ∉ F) :
    difference f (insert e U) F =
      difference (fun S ↦ f S - f (insert e S)) U F := by
  have hn : e ∉ U \ F := fun h' ↦ he (mem_sdiff.mp h').1
  rw [difference,insert_sdiff_of_notMem _ h,sum_powerset_insert hn,
    ← sum_add_distrib,difference]
  refine sum_congr rfl fun S hS ↦ ?_
  have hs : e ∉ S := fun h' ↦ hn (mem_powerset.mp hS h')
  rw [card_insert_of_notMem hs,union_insert,pow_succ]
  ring

theorem difference_insert (f : Finset E → R) (he : e ∉ U) (F : Finset E) :
    difference f (insert e U) (insert e F) =
      difference (fun S ↦ f (insert e S)) U F := by
  rw [difference,insert_sdiff_of_mem _ (mem_insert_self _ _),sdiff_insert,
    erase_eq_of_notMem (show e ∉ U \ F from fun h ↦ he (mem_sdiff.mp h).1),difference]
  simp_rw [insert_union]

theorem difference_sub (f g : Finset E → R) (U F : Finset E) :
    difference (fun S ↦ f S - g S) U F = difference f U F - difference g U F := by
  simp only [difference,mul_sub,sum_sub_distrib]

theorem difference_split (f : Finset E → R) (he : e ∉ U) (h : e ∉ F) :
    difference f (insert e U) F =
      difference f U F - difference f (insert e U) (insert e F) := by
  rw [difference_zero f he h,difference_insert f he,difference_sub]

theorem difference_const (c : R) (hx : (U \ F).Nonempty) :
    difference (fun _ ↦ c) U F = 0 := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨hem,hn⟩ := mem_sdiff.mp he
  rw [← insert_erase hem,difference_zero _ (notMem_erase _ _) hn,difference]
  simp

theorem difference_inverse (f : Finset E → R) (hs : S ⊆ U) :
    ∑ F ∈ U.powerset, (if S ⊆ F then difference f U F else 0) = f S := by
  induction U using Finset.induction_on generalizing S f with
  | empty =>
    have h : S = ∅ := by simpa using hs
    simp [h,difference_self]
  | @insert i T hi ih =>
    rw [sum_powerset_insert hi]
    by_cases h : i ∈ S
    · have ez : ∑ F ∈ T.powerset,
          (if S ⊆ F then difference f (insert i T) F else 0) = 0 := by
        refine sum_eq_zero fun F hF ↦ ite_eq_right (fun h' ↦ hi (mem_powerset.mp hF (h' h)))
      rw [ez,zero_add]
      have ht : S.erase i ⊆ T := by
        intro x hx
        obtain ⟨hn,hx⟩ := mem_erase.mp hx
        exact (mem_insert.mp (hs hx)).resolve_left hn
      rw [← insert_erase h]
      refine Eq.trans ?_ (ih (fun U ↦ f (insert i U)) ht)
      refine sum_congr rfl fun F _ ↦ ?_
      simp only [difference_insert f hi,
        show insert i (S.erase i) ⊆ insert i F ↔ S.erase i ⊆ F from
          ⟨fun hh x hx ↦ (mem_insert.mp (hh (mem_insert_of_mem hx))).resolve_left
            (mem_erase.mp hx).1,insert_subset_insert _⟩]
    · have ht : S ⊆ T := fun x hx ↦ (mem_insert.mp (hs hx)).resolve_left
        (fun eq ↦ h (eq ▸ hx))
      rw [← sum_add_distrib,← ih f ht]
      refine sum_congr rfl fun F hF ↦ ?_
      have hn : i ∉ F := fun h' ↦ hi (mem_powerset.mp hF h')
      have hs' : S ⊆ insert i F ↔ S ⊆ F := ⟨fun hh x hx ↦
          (mem_insert.mp (hh hx)).resolve_left (fun eq ↦ h (eq ▸ hx)),
        fun hh ↦ hh.trans (subset_insert _ _)⟩
      simp only [hs', difference_split _ hi hn]
      split <;> simp

/-- The sum restricted to upper sets omitting a fixed element is a
single first difference. -/
theorem difference_gain (f : Finset E → R) (he : e ∉ U) (hs : S ⊆ U) :
    ∑ F ∈ U.powerset, (if S ⊆ F then difference f (insert e U) F else 0) =
      f S - f (insert e S) := by
  refine Eq.trans ?_ (difference_inverse (fun W ↦ f W - f (insert e W)) hs)
  refine sum_congr rfl fun F hF ↦ ?_
  exact congrArg (fun b ↦ if S ⊆ F then b else (0:R))
    (difference_zero f he (fun h ↦ he (mem_powerset.mp hF h)))

end DegreeInvariants.Morse
