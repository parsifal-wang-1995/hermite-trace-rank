module

public import DegreeInvariants.RepeatedValue

/-!
# Exact recovery of a midpoint value from the central levels

The transition definition contains only the input matrix, norm,
discount, multiplicities and the finite radius. It does not use a
tensor functional, a continuous optimizer or a supporting vector.
The last theorems prove the identities on the placed tensors directly.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Three Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
  {g : Integral O} {V : Matrix I J O} {z : O} {m y : J → ℝ} {Q : ℝ} {D : ℕ}

def score (g : Integral O) (V : Matrix I J O) (Q : ℝ) (m : J → ℝ) (α : ℝ) (k : J → ℤ) :=
  problem (quoteMass g V) (fees Q m α) (mesh Q k)

def aboveZero (g : Integral O) (V : Matrix I J O) (Q : ℝ) (D : ℕ) (m : J → ℝ)
    (i : J) : Set ℝ :=
  {α | 0 < α ∧ ∀ k, allowed (radius J D) k →
    (∀ l, allowed (radius J D) l → score g V Q m α k ≤ score g V Q m α l) → 1 ≤ k i}

def transition (g : Integral O) (V : Matrix I J O) (Q : ℝ) (D : ℕ) (m : J → ℝ)
    (i : J) := sInf (aboveZero g V Q D m i)

namespace Data
variable (d : Data g V Q D m y)
include d

theorem threshold_set (i : J) :
    aboveZero g V Q D m i = Set.Ioi ((y i)⁻¹ ^ 2) := by
  ext α
  constructor
  · rintro ⟨hα,h⟩
    obtain ⟨k,hk,he⟩ := d.test hα
    refine (he i).mp (h k hk.valid ?_)
    simpa only [d.fee_eq,score] using hk.best
  intro hi
  have hα := (sq_nonneg (y i)⁻¹).trans_lt hi
  obtain ⟨k,hk,he⟩ := d.test hα
  refine ⟨hα,?_⟩
  intro l hl best
  have hle : d.family.eval α l ≤ d.family.eval α k := by
    rw [d.fee_eq]
    exact best _ hk.valid
  exact ((he i).mpr hi).trans (hk.least _ hl hle i)

theorem transition_eq (i : J) : transition g V Q D m i = (y i)⁻¹ ^ 2 := by
  rw [transition,d.threshold_set,csInf_Ioi]

theorem transition_is_chord (i : J) :
    d.family.terminal (radius J D) i (transition g V Q D m i) := by
  rw [d.transition_eq,← d.per_copy]
  exact d.family.density_spec _ _

end Data

variable [Nonempty J]

/-- Independently of the position of the continuous optimum, a finite
ratio of two increments realizes each transition. -/
theorem finite_chord (p : Laws g z) (depth : Depth g V (Q^D))
    (hq : 1 < Q) (hg : discrete g Q) (hn : ∀ j, ∃ i, V i j ≠ 0) (hm : pos m) (i : J) :
    ∃ k l, allowed (radius J D) k ∧ allowed (radius J D) l ∧ k < l ∧ k i < 1 ∧ 1 ≤ l i ∧
      transition g V Q D m i =
        (quoteMass g V (mesh Q l) - quoteMass g V (mesh Q k)) /
        (demand (fees Q m 1) (mesh Q k) - demand (fees Q m 1) (mesh Q l)) := by
  obtain ⟨y,d⟩ := continuous_inputs p depth hq hg hn hm
  obtain ⟨k,l,_,_,hk,hl,lt,_,h0,h1,e⟩ := d.transition_is_chord i
  exact ⟨k,l,hk.valid,hl.valid,lt,h0,h1,e⟩

/-- The formula for every matrix with nonzero columns. -/
theorem midpoint (p : Laws g z) (depth : Depth g V (Q^D))
    (hq : 1 < Q) (hg : discrete g Q) (hn : ∀ j, ∃ i, V i j ≠ 0) :
    Real.sqrt (p.val (copy V)) =
      ∑ i, Real.sqrt (transition g V Q D (fun _ ↦ 1) i) := by
  obtain ⟨y,d⟩ := continuous_inputs p depth hq hg hn (m := fun _ ↦ 1) (fun _ ↦ one_pos)
  rw [actual d p]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [d.transition_eq,Real.sqrt_sq (inv_pos.mpr (d.good i)).le]

/-- A single central slope per original column, even for unequal
positive repetition counts. The left side uses the actual expanded
sheet tensor. The right side only queries the original matrix. -/
theorem repeated_midpoint (p : Laws g z) (depth : Depth g V (Q^D))
    (hq : 1 < Q) (hg : discrete g Q) (hn : ∀ j, ∃ i, V i j ≠ 0)
    (r : J → ℕ) (hr : ∀ i, 0 < r i) :
    Real.sqrt (p.val (copy (spread V r))) =
      ∑ i, (r i:ℝ) * Real.sqrt (transition g V Q D (fun j ↦ (r j:ℝ)) i) := by
  obtain ⟨y,d⟩ := continuous_inputs p depth hq hg hn (m := fun i ↦ (r i:ℝ))
    (fun i ↦ Nat.cast_pos.mpr (hr i))
  rw [repeated_actual d p hr]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [d.transition_eq,Real.sqrt_sq (inv_pos.mpr (d.good i)).le,div_eq_mul_inv]

end DegreeInvariants.Grid
