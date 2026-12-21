module

public import DegreeInvariants.Restriction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The freely priced form of the minor formula at the midpoint

All computations here use the actual complementary maxima in Restriction.
After rescaling, the infimum on probability vectors is the square
of a minimum with an additive charge on the reciprocal prices.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Restriction
open Finset

variable {J : Type*} [DecidableEq J]
variable {S : Finset J} {w : Finset J → ℝ} {d z : J → ℝ}

def Positive (S : Finset J) (d : J → ℝ) : Prop := ∀ i ∈ S, 0 < d i
def simplex (S : Finset J) : Set (J → ℝ) :=
  {d | Positive S d ∧ ∑ i ∈ S, d i = 1}

omit [DecidableEq J] in
theorem simplex_admissible (hs : S.Nonempty) : Admissible S (simplex S) := by
  have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  refine ⟨⟨fun _ => (S.card : ℝ)⁻¹, (fun _ _ => inv_pos.mpr hc),?_⟩,?_⟩
  · simp [nsmul_eq_mul, hc.ne']
  intro d hd i hi
  exact ⟨hd.1 i hi, (single_le_sum (f := d) (fun j hj => (hd.1 j hj).le)
    hi).trans_eq hd.2⟩

theorem level_le_of_mem {k : ℕ} {A : Finset J} (h : A ∈ S.powersetCard k) :
    w A * (∏ i ∈ S \ A, d i) ≤ level w S d k := by
  rw [level,dite_eq_left (powersetCard_nonempty.mp ⟨A,h⟩)]
  exact le_sup' (fun B => w B * ∏ i ∈ S \ B, d i) h

theorem level_attained (w : Finset J → ℝ) (d : J → ℝ) {k : ℕ} (hk : k ≤ S.card) :
    ∃ A ∈ S.powersetCard k, level w S d k = w A * ∏ i ∈ S \ A, d i := by
  rw [level, dite_eq_left hk]
  exact exists_mem_eq_sup' _ _

theorem level_zero (hw : Valid w) (S : Finset J) (d : J → ℝ) :
    level w S d 0 = ∏ i ∈ S, d i := by
  obtain ⟨A,hA,he⟩ := level_attained w d (S := S) (Nat.zero_le _)
  have ha := card_eq_zero.mp (mem_powersetCard.mp hA).2
  simpa [ha,hw.empty] using he

theorem scaled_level (w : Finset J → ℝ) (S : Finset J) (d : J → ℝ)
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    level w S (fun i => c * d i) k = c^(S.card-k) * level w S d k := by
  by_cases hk : k ≤ S.card
  · have he (B : Finset J) (hb : B ∈ S.powersetCard k) :
        w B * (∏ i ∈ S \ B, c * d i) = c^(S.card-k) * (w B * ∏ i ∈ S \ B, d i) := by
      have e := mem_powersetCard.mp hb
      rw [prod_mul_distrib,prod_const,card_sdiff_of_subset e.1,e.2]
      ring
    obtain ⟨A,hA,eq⟩ := level_attained w d hk
    obtain ⟨B,hB,eq'⟩ := level_attained w (fun i => c * d i) hk
    apply le_antisymm
    · rw [eq',he B hB]
      exact mul_le_mul_of_nonneg_left (level_le_of_mem hB) (pow_nonneg hc.le _)
    · rw [eq,← he A hA]
      exact level_le_of_mem hA
  simp [level,hk]

def term (w : Finset J → ℝ) (S : Finset J) (d : J → ℝ) (k : ℕ) :=
  level w S d (k+1) / level w S d k

theorem scaled_trial (w : Finset J → ℝ) (S : Finset J) (d : J → ℝ)
    {c : ℝ} (hc : 0 < c) :
    trial w S (fun i => c*d i) = trial w S d / c := by
  unfold trial partialSum
  conv => rhs; rw [div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro k hk
  have hlt := mem_range.mp hk
  rw [← div_eq_mul_inv, scaled_level w S d hc, scaled_level w S d hc,
    show S.card-k = S.card-(k+1)+1 by omega, pow_succ, div_div, mul_comm (level w S d k),
    mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')]

/-- The normalization step uses no strict positivity of the minors. -/
theorem of_free_price (hs : S.Nonempty) (hz : Positive S z)
    (hb : trial w S z = ∑ i ∈ S, z i)
    (opt : ∀ d, Positive S d →
      trial w S z + (∑ i ∈ S, z i) ≤ trial w S d + ∑ i ∈ S, d i) :
    Reads w S (simplex S) ((∑ i ∈ S, z i)^2) := by
  let t := ∑ i ∈ S, z i
  have ht : 0 < t := sum_pos hz hs
  have low (d : J → ℝ) (hd : d ∈ simplex S) : t^2 ≤ trial w S d := by
    have ho := opt (fun i => t*d i) (fun i hi => mul_pos ht (hd.1 i hi))
    rw [hb,scaled_trial w S d ht,← mul_sum,hd.2,mul_one] at ho
    change t + t ≤ trial w S d / t + t at ho
    rw [sq]
    exact (le_div_iff₀ ht).mp (le_of_add_le_add_right ho)
  refine IsLeast.isGLB ⟨?_,?_⟩
  · refine ⟨fun i => t⁻¹*z i,⟨fun i hi => mul_pos (inv_pos.mpr ht) (hz i hi),?_⟩,?_⟩
    · rw [← mul_sum]
      exact inv_mul_cancel₀ ht.ne'
    rw [scaled_trial w S z (inv_pos.mpr ht),hb,div_inv_eq_mul,sq]
  · rintro _ ⟨d,hd,rfl⟩
    exact low d hd

end DegreeInvariants.Restriction
