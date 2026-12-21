module

public import DegreeInvariants.BoxClipping
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Real.Sqrt

/-!
# A multiplicative grid with a consistent tie convention

The smaller grid point wins a tie. This convention preserves
every comparison between two prices shifted by integer powers,
including comparisons exactly on a wall.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Finset

variable {Q θ x y : ℝ} {K k l : ℤ}

def Rounds (Q θ x : ℝ) (k : ℤ) : Prop :=
  θ * Q^(k-1) < x ∧ x ≤ θ * Q^k

structure Scale (Q θ : ℝ) : Prop where
  one : 1 < θ
  top : θ < Q

namespace Scale
variable (s : Scale Q θ)
include s

theorem big : 1 < Q := s.one.trans s.top

theorem positive : 0 < Q := zero_lt_one.trans s.big

theorem locate (hx : Q^(-K) ≤ x ∧ x ≤ Q^K) :
    ∃ k ∈ Icc (-K) K, Rounds Q θ x k := by
  let U := (Icc (-K) K).filter (fun z ↦ x ≤ θ * Q^z)
  have hK := (zpow_le_zpow_iff_right₀ s.big).mp (hx.1.trans hx.2)
  have h : U.Nonempty := ⟨K,mem_filter.mpr ⟨mem_Icc.mpr ⟨hK,le_rfl⟩,
    hx.2.trans (le_mul_of_one_le_left (zpow_pos s.positive K).le s.one.le)⟩⟩
  let k := U.min' h
  obtain ⟨hk,high⟩ := mem_filter.mp (U.min'_mem h)
  refine ⟨k,hk,?_,high⟩
  by_cases bot : k = -K
  · calc
      _ < Q * Q^(k-1) := mul_lt_mul_of_pos_right s.top (zpow_pos s.positive _)
      _ = Q^(-K) := by rw [mul_comm,← zpow_add_one₀ s.positive.ne',sub_add_cancel,bot]
      _ ≤ x := hx.1
  have hk' : -K ≤ k ∧ k ≤ K := mem_Icc.mp hk
  by_contra! he
  have hmem : k-1 ∈ U := mem_filter.mpr ⟨mem_Icc.mpr (by omega),he⟩
  have : k ≤ k-1 := U.min'_le _ hmem
  omega

theorem shifted (hx : Rounds Q θ x k) (hy : Rounds Q θ y l) {a b : ℤ}
    (h : Q^a * x ≤ Q^b * y) : Q^a * Q^k ≤ Q^b * Q^l := by
  rw [← zpow_add₀ s.positive.ne',← zpow_add₀ s.positive.ne']
  by_contra! hm
  have hl := (zpow_lt_zpow_iff_right₀ s.big).mp hm
  have cmp : b+l ≤ a+(k-1) := by omega
  have he : Q^b * (θ * Q^l) ≤ Q^a * (θ * Q^(k-1)) := by
    rw [mul_left_comm _ θ,mul_left_comm (Q^a) θ,← zpow_add₀ s.positive.ne',
      ← zpow_add₀ s.positive.ne']
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ s.big.le cmp)
      (zero_le_one.trans s.one.le)
  exact ((mul_lt_mul_of_pos_left hx.1 (zpow_pos s.positive _)).trans_le
    (h.trans ((mul_le_mul_of_nonneg_left hy.2 (zpow_pos s.positive _).le).trans he))).false

theorem threshold (hx : Rounds Q θ x k) : 1 ≤ k ↔ θ < x := by
  have hp := (zero_lt_one.trans s.one).le
  constructor
  · intro hk
    exact lt_of_le_of_lt (le_mul_of_one_le_right hp
      (one_le_zpow₀ s.big.le (show 0 ≤ k-1 by omega))) hx.1
  intro h
  by_contra! hn
  exact h.not_ge (hx.2.trans (mul_le_of_le_one_right hp
    (zpow_le_one_of_nonpos₀ s.big.le (by omega))))

theorem interior {a : ℤ} (hx : Rounds Q θ x k) (ha : a < k) : Q^a < x := by
  exact ((zpow_le_zpow_right₀ s.big.le (show a ≤ k-1 by omega)).trans
    (le_mul_of_one_le_left (zpow_pos s.positive _).le s.one.le)).trans_lt hx.1

theorem exterior {a : ℤ} (hx : Rounds Q θ x k) (ha : k < a) : x < Q^a := by
  refine hx.2.trans_lt ?_
  calc
    _ < Q * Q^k := mul_lt_mul_of_pos_right s.top (zpow_pos s.positive _)
    _ = Q^(k+1) := by rw [zpow_add_one₀ s.positive.ne',mul_comm]
    _ ≤ _ := zpow_le_zpow_right₀ s.big.le (by omega)

end Scale
end DegreeInvariants.Grid
