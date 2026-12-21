module

public import DegreeInvariants.PrincipalCuts

/-!
# The finite principal partition for a given matrix

The parameters are the matrix, the reciprocal discount Q, a bound
D on the pivot orders and positive multiplicities m. The variable
price y is the minimizer of the unscaled continuous problem.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Restriction Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I]
  [Fintype J] [DecidableEq J] {g : Integral O} {V : Matrix I J O}
  {Q : ℝ} {m y : J → ℝ} {D : ℕ}

def fees (Q : ℝ) (m : J → ℝ) (α : ℝ) (i : J) := α * Q * m i
def demand (m : J → ℝ) (v : J → ℝ) := ∑ i, m i / v i

/-- The continuous hypotheses. The first-order conditions are assumed
only on the bounded boxes. The output levels and discrete inequalities
are proved, not supplied. -/
structure Data (g : Integral O) (V : Matrix I J O) (Q : ℝ) (D : ℕ) (m y : J → ℝ) : Prop where
  disc : discrete g Q
  big : 1 < Q
  counts : pos m
  good : pos y
  best : ∀ v, pos v → v ≠ y → problem (quoteMass g V) m y < problem (quoteMass g V) m v
  shape : ∀ α, 0 < α → Geometry (problem (quoteMass g V) (fees Q m α)) (Q^D)
  boxes : ∀ α, 0 < α → ∃ u,
    (∀ i, Q^(-radius J D) ≤ u i ∧ u i ≤ Q^(radius J D)) ∧
    (∀ v, (∀ i, Q^(-radius J D) ≤ v i ∧ v i ≤ Q^(radius J D)) →
      problem (quoteMass g V) (fees Q m α) u ≤ problem (quoteMass g V) (fees Q m α) v) ∧
    Support Q (radius J D) (quoteMass g V) (fees Q m α) u

theorem scaled_mass (g : Integral O) (V : Matrix I J O) (x : J → ℝ)
    {c : ℝ} (h : 0 < c) :
    quoteMass g V (fun i ↦ c*x i) = c * quoteMass g V x := by
  simp only [quoteMass,cost,mul_inv]
  rw [scaled_trial _ _ _ (inv_pos.mpr h),div_inv_eq_mul,mul_comm]

omit [DecidableEq J] in
theorem demand_modular (m : J → ℝ) (Q : ℝ) (k l : J → ℤ) :
    demand m (mesh Q (k ⊓ l)) + demand m (mesh Q (k ⊔ l)) =
      demand m (mesh Q k) + demand m (mesh Q l) := by
  unfold demand
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases le_total (k i) (l i) with e|e
  · simp [mesh,inf_eq_left.mpr e,sup_eq_right.mpr e]
  simp [mesh,inf_eq_right.mpr e,sup_eq_left.mpr e,add_comm]

omit [DecidableEq J] in
theorem penalty_strict (hm : pos m) (hq : 1 < Q) :
    StrictAnti fun k : J → ℤ ↦ demand m (mesh Q k) := by
  intro x y h
  obtain ⟨hxy,i,hi⟩ := Pi.lt_def.mp h
  have hp := zero_lt_one.trans hq
  exact sum_lt_sum (fun j _ ↦ div_le_div_of_nonneg_left (hm j).le
    (zpow_pos hp _) (zpow_le_zpow_right₀ hq.le (hxy j)))
    ⟨i,mem_univ _,div_lt_div_of_pos_left (hm i) (zpow_pos hp _) (zpow_lt_zpow_right₀ hq hi)⟩

namespace Data
variable (d : Data g V Q D m y)
include d

theorem mass_sub (k l : J → ℤ) :
    quoteMass g V (mesh Q (k ⊓ l)) + quoteMass g V (mesh Q (k ⊔ l)) ≤
      quoteMass g V (mesh Q k) + quoteMass g V (mesh Q l) := by
  have el : mesh Q k ⊓ mesh Q l = mesh Q (k ⊓ l) := by
    funext i
    change min (Q^k i) (Q^l i) = Q^min (k i) (l i)
    exact (Monotone.map_min (f := fun a : ℤ ↦ Q^a) (fun _ _ ↦ zpow_le_zpow_right₀ d.big.le)).symm
  have eh : mesh Q k ⊔ mesh Q l = mesh Q (k ⊔ l) := by
    funext i
    change max (Q^k i) (Q^l i) = Q^max (k i) (l i)
    exact (Monotone.map_max (f := fun a : ℤ ↦ Q^a) (fun _ _ ↦ zpow_le_zpow_right₀ d.big.le)).symm
  have h := (d.shape 1 one_pos).sub _ _ (mesh_pos d.big k) (mesh_pos d.big l)
  rw [el,eh] at h
  have u := demand_modular (fees Q m 1) Q k l
  unfold problem at h
  unfold demand at u
  linarith

def family (d : Data g V Q D m y) : Family J where
  mass k := quoteMass g V (mesh Q k)
  charge k := demand (fees Q m 1) (mesh Q k)
  strict := penalty_strict
    (fun i ↦ mul_pos (mul_pos one_pos (zero_lt_one.trans d.big)) (d.counts i)) d.big
  sub := d.mass_sub
  modular := demand_modular _ _

theorem fee_eq (α : ℝ) : d.family.eval α =
    (fun k ↦ problem (quoteMass g V) (fees Q m α) (mesh Q k)) := by
  funext k
  change _ + α * demand (fees Q m 1) (mesh Q k) = _ + _
  unfold demand
  rw [Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ by unfold fees; ring

theorem scaled_best {α : ℝ} (hα : 0 < α) :
    let c := Real.sqrt (α*Q)
    ∀ w, pos w → w ≠ (fun i ↦ c*y i) →
      problem (quoteMass g V) (fees Q m α) (fun i ↦ c*y i) <
        problem (quoteMass g V) (fees Q m α) w := by
  intro c w hw hne
  have hp := mul_pos hα (zero_lt_one.trans d.big)
  have hc : 0 < c := Real.sqrt_pos_of_pos hp
  have he : c^2 = α*Q := Real.sq_sqrt hp.le
  have identity (x : J → ℝ) :
      problem (quoteMass g V) (fees Q m α) (fun i ↦ c*x i) =
      c * problem (quoteMass g V) m x := by
    unfold problem
    rw [scaled_mass g V _ hc,mul_add,Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [fees,← he,div_mul_eq_div_div, sq, mul_assoc, mul_div_cancel_left₀ _ hc.ne',mul_div_assoc]
  let v := fun i ↦ w i / c
  have hw' : w = fun i ↦ c*v i := funext fun i ↦ (mul_div_cancel₀ _ hc.ne').symm
  have hv : v ≠ y := fun h ↦ hne (hw'.trans (by rw [h]))
  rw [identity,hw',identity]
  exact mul_lt_mul_of_pos_left (d.best v (fun i ↦ div_pos (hw i) hc) hv) hc

end Data
end DegreeInvariants.Grid
