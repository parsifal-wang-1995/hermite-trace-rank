module

public import DegreeInvariants.BinaryRecovery
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Symmetries of two-power experiments at integral ratios

The transform is injective and commutes with relabelling. A whole
line with q+1 points becomes invisible at the pair of powers a, aq.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reciprocal
open Finset Genus

variable {E : Type} [DecidableEq E] {r s : Finset E → ℕ}

theorem transform_injective : Function.Injective (transform (E := E)) := by
  intro D D' he
  funext F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have h := congrFun he F
    unfold transform at h
    have hF : F ∈ F.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ _ hF,← sum_erase_add (f := fun A ↦ (-1)^A.card * D' A) _ hF] at h
    have he' : (∑ A ∈ F.powerset.erase F, (-1)^A.card * D A) =
        ∑ A ∈ F.powerset.erase F, (-1)^A.card * D' A := by
      apply sum_congr rfl
      intro A hA
      have ho := mem_erase.mp hA
      rw [ih A (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ho.2,ho.1⟩)]
    rw [he'] at h
    exact mul_left_cancel₀ (by simp) (add_left_cancel (mul_left_cancel₀ (by simp) h))

theorem invisible_line {q : ℕ} (hq : 2 ≤ q) (a : ℕ) {F : Finset E}
    (hf : F.card = q+1) (hu : ∀ A ⊆ F, r A = min A.card 2) :
    inside a (a*q) r F = 0 := by
  have hr : r F = 2 := by rw [hu F Subset.rfl,hf]; omega
  let f (A : Finset E) := (-1:ℤ)^A.card
  have hzero : ∑ A ∈ F.powerset, f A = 0 :=
    sum_powerset_neg_one_pow_card_of_nonempty (card_pos.mp (by omega))
  have h1 : (F.powerset.filter fun A ↦ A.card = 1) = F.powersetCard 1 := by
    ext
    simp
  have h0 : (F.powerset.filter fun A ↦ A = ∅) = {∅} := by ext; simp; grind
  have rep (A : Finset E) (hA : A ∈ F.powerset) :
      (-1:ℤ)^A.card * ((a:ℤ)^r A * ((↑(a*q : ℕ)):ℤ)^(r F - r A)) =
      f A * (a:ℤ)^2 + (if A = ∅ then (a:ℤ)^2*((q:ℤ)^2-1) else 0) +
        (if A.card = 1 then (a:ℤ)^2*(1-q) else 0) := by
    rw [hr,hu A (mem_powerset.mp hA),Nat.cast_mul]
    by_cases h : A = ∅
    · subst A; simp [f]; ring
    by_cases h' : A.card = 1
    · simp [f,h,h']; ring
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp h)
    rw [min_eq_right (by omega : 2 ≤ A.card),Nat.sub_self,pow_zero,mul_one,
      ite_eq_right h,ite_eq_right h',add_zero,add_zero]
  unfold inside
  rw [sum_congr rfl rep,sum_add_distrib,sum_add_distrib,← sum_mul,hzero,
    ← sum_filter,← sum_filter,h0,h1,sum_singleton,sum_const,card_powersetCard,hf,
    Nat.choose_one_right,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

variable [Fintype E]

def reading (a b : ℕ) (r : Finset E → ℕ) := transform (twoCosts a b r)

theorem reading_natural (a b : ℕ) (p : Equiv.Perm E)
    (hr : ∀ A, s A = r (p.finsetCongr A)) (F : Finset E) :
    reading a b s F = reading a b r (p.finsetCongr F) := by
  have h (A : Finset E) : twoCosts a b s A = twoCosts a b r (p.finsetCongr A) := by
    unfold twoCosts
    rw [hr,Equiv.finsetCongr_apply,map_univ_equiv]
    congr 1
    refine Fintype.sum_equiv p.finsetCongr _ _ fun S ↦ ?_
    simp only [hr,Equiv.finsetCongr_apply,map_inter,card_map]
  unfold reading transform
  have hc : (p.finsetCongr F).card = F.card := card_map p.toEmbedding
  rw [hc]
  congr 1
  refine sum_bijective _ p.finsetCongr.bijective ?_ ?_
  · simp only [mem_powerset,Equiv.finsetCongr_apply,map_subset_map,implies_true]
  intro A _
  rw [h]
  simp only [Equiv.finsetCongr_apply,card_map]

end DegreeInvariants.Reciprocal
