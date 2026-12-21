module

public import DegreeInvariants.MinorPricing
public import DegreeInvariants.MinorWeights
public import Mathlib.Analysis.Real.Sqrt

/-!
# A value defined on every integral matrix

We take the actual real infimum of the minor formula at the midpoint.
The argument gives its nonnegativity and the inverse comparison without
any minimizer, certificate or variational-oracle hypotheses.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Restriction
open Finset

variable {J : Type*} [DecidableEq J] {S : Finset J} {w v : Finset J → ℝ}

def infimum (w : Finset J → ℝ) (S : Finset J) : ℝ :=
  sInf (trial w S '' simplex S)

def midpointValue (w : Finset J → ℝ) (S : Finset J) : ℝ :=
  Real.sqrt (infimum w S)

theorem lower_bound (hw : Valid w) (hs : S.Nonempty) :
    (0:ℝ) ∈ lowerBounds (trial w S '' simplex S) := by
  rintro _ ⟨d,hd,rfl⟩
  have hm (k : ℕ) (hk : k ≤ S.card) : 0 ≤ level w S d k :=
    (level_bounds hw ((simplex_admissible hs).2 d hd) _ hk).1.1
  exact sum_nonneg fun k hk ↦ div_nonneg (hm (k+1) (mem_range.mp hk))
    (hm k (mem_range.mp hk).le)

theorem infimum_reads (hw : Valid w) (hs : S.Nonempty) :
    Reads w S (simplex S) (infimum w S) :=
  isGLB_csInf ((simplex_admissible hs).1.image _) ⟨0,lower_bound hw hs⟩

theorem infimum_nonneg (hw : Valid w) (hs : S.Nonempty) :
    0 ≤ infimum w S :=
  (infimum_reads hw hs).2 (lower_bound hw hs)

theorem midpoint_hierarchy (hw : Valid w) (hv : Valid v) (k : ℕ) :
    (∀ S, S.Nonempty → S.card ≤ k → midpointValue w S = midpointValue v S) ↔
      (∀ S : Finset J, S.card ≤ k → w S = v S) := by
  rw [← hierarchy hw hv simplex (infimum w) (infimum v) k
    (fun S hs _ ↦ simplex_admissible hs) (fun S hs _ ↦ infimum_reads hw hs)
    (fun S hs _ ↦ infimum_reads hv hs)]
  exact forall_congr' fun S ↦ forall_congr' fun hs ↦ forall_congr' fun _ ↦
    Real.sqrt_inj (infimum_nonneg hw hs) (infimum_nonneg hv hs)

theorem exact_matrix_hierarchy {O I H : Type*} [CommRing O]
    [Fintype I] [Nonempty I] [Fintype H] [Nonempty H]
    (g : Gauge O ℝ) (U : Matrix I J O) (V : Matrix H J O) (k : ℕ) :
    (∀ S, S.Nonempty → S.card ≤ k →
      midpointValue (weight g U) S = midpointValue (weight g V) S) ↔
      (∀ S : Finset J, S.card ≤ k → weight g U S = weight g V S) :=
  midpoint_hierarchy (weight_valid _ _) (weight_valid _ _) _

end DegreeInvariants.Restriction
