module

public import DegreeInvariants.BranchPrices
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Uniformly isolating a finite expansion without an exponent cutoff

The comparison expansion may have arbitrarily large exponents.
The target has distinct powers, known term count, and largest
exponent at most D. This yields a stopping rule for interval data.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.BranchDigits
open Finset

variable {q : ℝ} {D m : ℕ} {S T : Finset ℕ}

def value (q : ℝ) (S : Finset ℕ) := ∑ i ∈ S, q^i

theorem tail (hq : 0 < q) (hu : q ≤ 1/2) {r : ℕ} (h : ∀ i ∈ S, r < i) :
    value q S ≤ q^r-q^(r+S.card) := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · simp [hS,value]
    let i := S.min' hS
    have hi : i ∈ S := S.min'_mem hS
    have hle := h i hi
    have hh : ∀ j ∈ S.erase i, r+1 < j := by
      intro j hj
      have hk : i ≤ j := min'_le _ _ (mem_erase.mp hj).2
      have := (mem_erase.mp hj).1
      omega
    have ht := ih _ (erase_ssubset hi) hh
    have hc : r+1+(S.erase i).card = r+S.card := by
      have := card_erase_add_one hi
      omega
    rw [hc] at ht
    have hm : q^i ≤ q^(r+1) := pow_le_pow_of_le_one hq.le (by linarith) hle
    have hx : 2*q^(r+1) ≤ q^r := by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hu (pow_pos hq r).le]
    unfold value at *
    rw [← sum_erase_add _ _ hi]
    linarith

theorem first_missing (hq : 0 < q) (hu : q ≤ 1/2)
    (hS : S.Nonempty) (hT : T.card ≤ m) (hD : S.min' hS ≤ D)
    (hlt : ∀ i ∈ T, S.min' hS < i) :
    q^(D+m) ≤ value q S - value q T := by
  have hx := tail hq hu hlt
  have hy : q^(S.min' hS) ≤ value q S :=
    single_le_sum (f := fun i ↦ q^i) (fun i _ ↦ (pow_pos hq i).le) (min'_mem S hS)
  have hz := pow_le_pow_of_le_one hq.le (show q ≤ 1 by linarith) (Nat.add_le_add hD hT)
  linarith

theorem separated (hq : 0 < q) (hu : q ≤ 1/2)
    (ht : T.card ≤ S.card) (hD : ∀ i ∈ S, i ≤ D) (hne : S ≠ T) :
    q^(D+S.card) ≤ |value q S - value q T| := by
  have hS : (S \ T).Nonempty := by
    by_contra he
    have hh := not_nonempty_iff_eq_empty.mp he
    exact hne (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp hh) ht)
  have hd := hD _ (mem_sdiff.mp (min'_mem _ hS)).1
  have eq : value q S - value q T = value q (S \ T) - value q (T \ S) := by
    have hs := sum_inter_add_sum_sdiff S T (fun i ↦ q^i)
    have ht' := sum_inter_add_sum_sdiff T S (fun i ↦ q^i)
    rw [inter_comm T] at ht'
    unfold value
    linarith
  rw [eq]
  by_cases h : ∀ i ∈ T \ S, (S \ T).min' hS < i
  · exact (first_missing hq hu hS (card_le_card sdiff_subset |>.trans ht)
      hd h).trans (le_abs_self _)
  push Not at h
  obtain ⟨i,hi,hlt⟩ := h
  have hT : (T \ S).Nonempty := ⟨i,hi⟩
  have he : (T \ S).min' hT < (S \ T).min' hS := by
    apply lt_of_le_of_ne ((min'_le _ i hi).trans hlt)
    intro H
    have h₁ := min'_mem _ hT
    rw [H] at h₁
    exact (mem_sdiff.mp h₁).2 (mem_sdiff.mp (min'_mem _ hS)).1
  rw [abs_sub_comm]
  exact (first_missing hq hu hT (card_le_card sdiff_subset) (he.le.trans hd)
    (fun j hj ↦ he.trans_le (min'_le _ j hj))).trans (le_abs_self _)

theorem isolated (hq : 0 < q) (hu : q ≤ 1/2)
    (ht : T.card = S.card) (hD : ∀ i ∈ S, i ≤ D)
    {lo hi : ℝ} (hs : value q S ∈ Set.Icc lo hi) (hb : value q T ∈ Set.Icc lo hi)
    (hw : hi-lo < q^(D+S.card)) : S = T := by
  by_contra h
  have hh := separated hq hu ht.le hD h
  have h₁ := hs.1
  have h₂ := hs.2
  have h₃ := hb.1
  have h₄ := hb.2
  have ht' : |value q S - value q T| ≤ hi-lo := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (hh.trans ht').not_gt hw

end DegreeInvariants.BranchDigits
