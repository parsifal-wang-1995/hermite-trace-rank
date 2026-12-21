module

public import DegreeInvariants.MobiusNonzero
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Labelled mixed degree recovery

At threshold t use endpoint powers (1,t) on A and (t,t+1) elsewhere.
This file starts from the mixed integer degree formula. It proves
that one common t > 2^n detects all flats, and hence all ranks.
-/

@[expose] public section
namespace DegreeInvariants.Reciprocal
open Finset Genus

variable {E : Type} [Fintype E] [DecidableEq E] {r r' : Finset E → ℕ}

def mixed (r : Finset E → ℕ) (t : ℤ) (A : Finset E) : ℤ :=
  ∑ S : Finset E, (-1)^(r univ + S.card) * t^(r (S ∩ A) + (r univ - r (S ∪ A))) *
    (t+1)^(r S - r (S ∩ A))

theorem zero_mixed (hr : RankAxioms r) (hl : Loopless r) (A : Finset E) :
    mixed r 0 A = (-1)^r A * Spanning r A Aᶜ := by
  have h : (Aᶜ).powerset = univ.filter fun S ↦ S ⊆ Aᶜ := by ext; simp
  rw [mixed,Spanning,h,union_compl,sum_filter,mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have he : r (S ∩ A) = 0 ↔ S ⊆ Aᶜ := by
    rw [subset_compl_iff_disjoint_right,disjoint_iff_inter_eq_empty]
    refine ⟨fun he ↦ ?_,fun he ↦ he ▸ hr.empty⟩
    by_contra! hd
    obtain ⟨e,hi⟩ := hd
    have hle := hr.mono (singleton_subset_iff.mpr hi)
    rw [hl, he] at hle
    omega
  have hs : r (S ∪ A) ≤ r univ := hr.mono (subset_univ _)
  by_cases hx : S ⊆ Aᶜ
  · rw [he.mpr hx,ite_eq_left hx,union_comm A S]
    by_cases hy : r (S ∪ A) = r univ
    · have hi := hr.mono (subset_univ A)
      simp only [hy, Nat.sub_self, zero_add, pow_zero,mul_one,one_pow,ite_true,← pow_add]
      rw [show r A + (r univ - r A + S.card) = r univ + S.card by omega]
    simp [hy,zero_pow (by omega : r univ - r (S ∪ A) ≠ 0)]
  have hn : r (S ∩ A) ≠ 0 := he.not.mpr hx
  rw [zero_pow (by omega : r (S ∩ A) + (r univ - r (S ∪ A)) ≠ 0)]
  simp [hx]

theorem detects_flat (hr : RankAxioms r) (hl : Loopless r) (A : Finset E) :
    mixed r 0 A ≠ 0 ↔ Flat r A := by
  rw [zero_mixed hr hl,mul_ne_zero_iff, spanning_ne_iff hr]
  simp [NoLoops,Flat]

theorem zero_mixed_bound (r : Finset E → ℕ) (A : Finset E) :
    |mixed r 0 A| ≤ (2:ℤ)^Fintype.card E := by
  rw [mixed]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Finset E, (1:ℤ) := by
      refine sum_le_sum fun S _ ↦ ?_
      rw [zero_pow_eq]
      split <;> simp [abs_pow]
    _ = _ := by simp

theorem mixed_mod (r : Finset E → ℕ) (A : Finset E) (t : ℤ) :
    mixed r 0 A ≡ mixed r t A [ZMOD t] := by
  have hx : 0 ≡ t [ZMOD t] := Int.modEq_iff_dvd.mpr (by simp)
  rw [mixed,mixed,Int.modEq_iff_dvd,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro S _
  rw [← Int.modEq_iff_dvd]
  exact ((Int.ModEq.refl _).mul (hx.pow _)).mul ((hx.add (Int.ModEq.refl 1)).pow _)

/-- No primality assumption is required, and every assignment uses
the same threshold. -/
theorem mixed_flat (hr : RankAxioms r) (hl : Loopless r) (A : Finset E) {t : ℤ}
    (ht : (2:ℤ)^Fintype.card E < t) :
    ¬t ∣ mixed r t A ↔ Flat r A := by
  rw [← detects_flat hr hl]
  have hu := Int.modEq_iff_dvd.mp (mixed_mod r A t)
  have hsmall := (zero_mixed_bound r A).trans_lt ht
  constructor
  · intro h he
    rw [he,sub_zero] at hu
    exact h hu
  intro hne hd
  have hd' : t ∣ mixed r 0 A := by
    simpa using dvd_sub hd hu
  exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by
    have he := hsmall.trans_le (le_abs_self t)
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at he
    exact_mod_cast he))

theorem mixed_recovery (hr : RankAxioms r) (hl : Loopless r)
    (hr' : RankAxioms r') (hl' : Loopless r') {t : ℤ}
    (ht : (2:ℤ)^Fintype.card E < t) :
    mixed r t = mixed r' t ↔ r = r' := by
  constructor
  · intro h
    apply flats_determine hr hr'
    intro A
    rw [← mixed_flat hr hl A ht,← mixed_flat hr' hl' A ht,h]
  rintro rfl
  rfl

end DegreeInvariants.Reciprocal
