module

public import DegreeInvariants.CentralTheorem
public import DegreeInvariants.PairFormula

/-!
# Actual two-site readings of the shifted columns

Clearing a common denominator in the prices changes every level
maximum by the same factor. The resulting ratios are precisely
the unpriced matrix terms, hence equal to the pair functional.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Restriction Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [DecidableEq J]
  {g : Integral O} {V : Matrix I J O} {a : J → O} {Q : ℝ} {K : ℤ} {z : O}

def scaled (V : Matrix I J O) (a : J → O) :=
  Matrix.of fun i j ↦ a j * V i j

theorem scaled_weight (g : Integral O) (V : Matrix I J O) (a : J → O) (S : Finset J) :
    weight g.toGauge (scaled V a) S = weight g.toGauge V S * ∏ j ∈ S, g.val (a j) := by
  classical
  unfold weight
  rw [sup'_mul₀ (prod_nonneg fun _ _ ↦ g.nonneg _)]
  refine sup'_congr _ rfl fun f _ ↦ ?_
  unfold minorValue
  let M := V.submatrix f (fun j : ↥S ↦ j.val)
  have e : (scaled V a).submatrix f (fun j : ↥S ↦ j.val) =
      Matrix.of (fun i j ↦ a j.val * M i j) := rfl
  rw [e,Matrix.det_mul_row,g.mul,g.prod,prod_coe_sort S (fun j ↦ g.val (a j)),mul_comm]

variable [Fintype J]

theorem scaled_max (g : Integral O) (V : Matrix I J O)
    (ha : ∀ i, 0 < g.val (a i)) (k : ℕ) :
    level (weight g.toGauge (scaled V a)) univ (fun _ ↦ 1) k =
      level (weight g.toGauge V) univ (fun i ↦ (g.val (a i))⁻¹) k * ∏ i, g.val (a i) := by
  by_cases hk : k ≤ (univ : Finset J).card
  · rw [level,level,dite_eq_left hk,dite_eq_left hk,sup'_mul₀
      (prod_nonneg fun _ _ ↦ g.nonneg _)]
    refine sup'_congr _ rfl fun S _ ↦ ?_
    rw [scaled_weight,prod_const_one,mul_one,prod_inv_distrib,
      ← prod_sdiff (subset_univ S),mul_assoc,← mul_assoc _ (∏ _ ∈ univ \ S, _)]
    rw [inv_mul_cancel₀ (prod_pos (fun i _ ↦ ha i)).ne',one_mul]
  rw [level,level,dite_eq_right hk,dite_eq_right hk,zero_mul]

theorem scaled_pair (p : Laws g z) (V : Matrix I J O) (ha : ∀ i, 0 < g.val (a i)) :
    pair p (scaled V a) = quoteMass g V (fun i ↦ g.val (a i)) := by
  rw [pair_formula]
  unfold quoteMass cost trial partialSum
  refine sum_congr rfl fun i _ ↦ ?_
  rw [scaled_max g V ha,scaled_max g V ha,mul_div_mul_right _ _ (prod_pos
    (fun i _ ↦ ha i)).ne']

def moved (V : Matrix I J O) (t : O) (K : ℤ) (k : J → ℤ) :=
  scaled V (fun i ↦ t ^ (K-k i).toNat)

theorem shifted (p : Laws g z) (V : Matrix I J O) {t : O} (ht : g.val t = Q⁻¹)
    (hq : 1 < Q) {k : J → ℤ} (hk : allowed K k) :
    Q^K * pair p (moved V t K k) = quoteMass g V (mesh Q k) := by
  have hp := zero_lt_one.trans hq
  have e : (fun i ↦ g.val (t ^ (K-k i).toNat)) = fun i ↦ (Q^K)⁻¹ * mesh Q k i := by
    funext i
    have h0 := (mem_Icc.mp (hk i)).2
    rw [g.pow,ht,inv_pow,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h0),
      zpow_sub₀ hp.ne',mesh,inv_div,div_eq_mul_inv,mul_comm]
  have hn : ∀ i, 0 < g.val (t ^ (K-k i).toNat) := by
    intro i
    rw [g.pow,ht]
    exact pow_pos (inv_pos.mpr hp) _
  rw [moved,scaled_pair p V hn,e,scaled_mass _ _ _ (inv_pos.mpr (zpow_pos hp _)),
    ← mul_assoc,mul_inv_cancel₀ (zpow_pos hp _).ne',one_mul]

end DegreeInvariants.Grid
