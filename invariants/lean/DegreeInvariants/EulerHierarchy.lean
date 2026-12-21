module

public import DegreeInvariants.EulerRanks
public import DegreeInvariants.OverlapStars

/-!
# Main results for the small-sheet hierarchy

The finite model uses a common rank cap h, a common size cap n and
the index type I of observations. Its weights are precisely those
forced by the Euler characteristics of the zero-set intersections
on general projective flag layers. The marked evaluation uses one
column per outcome, one per input and one origin.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Genus Reconstruction Finset

variable {I J E F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {r : Finset E → ℕ} {s : Finset F → ℕ} {h n : ℕ}

def gapSize (I : Type) [Fintype I] [DecidableEq I] (n h : ℕ) :=
  Fintype.card (Bin I (Level h)) + n + Fintype.card I + 1

def place (I : Type) [Fintype I] [DecidableEq I] (n h : ℕ) :
    Bin I (Level h) ↪ Fin (gapSize I n h) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by unfold gapSize; omega))

def integral (I : Type) [Fintype I] [DecidableEq I] (n h : ℕ)
    (r : Finset E → ℕ) := eulerValue (place I n h) r

theorem integral_iff (hr : ∀ A, r A ≤ h) (hs : ∀ B, s B ≤ h) :
    integral I n h r = integral I n h s ↔ poly I r = poly I s :=
  euler_iff_overlap (place I n h) (Nat.succ_pos _) hr hs

theorem integral_degrees (hr : ∀ A, r A ≤ h) (hs : ∀ B, s B ≤ h) :
    integral I n h r = integral I n h s ↔ degreePolynomial I r = degreePolynomial I s :=
  (integral_iff hr hs).trans degrees_iff_overlap.symm

theorem integral_down [Nonempty I] (hr : ∀ A, r A ≤ h) (hs : ∀ B, s B ≤ h)
    (hn : Fintype.card J ≤ Fintype.card I)
    (he : integral I n h r = integral I n h s) :
    integral J n h r = integral J n h s :=
  (integral_iff hr hs).mpr (poly_down ((integral_iff hr hs).mp he) hn)

theorem integral_strict (k : ℕ) (hk : 0 < k) (d : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (u v : P → Fin 3 → ℚ),
      d < Fintype.card P ∧ Plane (rationalRank u) ∧ Plane (rationalRank v) ∧
      integral (Fin k) (Fintype.card P) 3 (rationalRank u) =
        integral (Fin k) (Fintype.card P) 3 (rationalRank v) ∧
      integral (Fin (k+1)) (Fintype.card P) 3 (rationalRank u) ≠
        integral (Fin (k+1)) (Fintype.card P) 3 (rationalRank v) := by
  obtain ⟨P,_,_,u,v,hn,hu,hv,he,hne⟩ := overlap_strict k hk d
  have h₁ (A : Finset P) : rationalRank u A ≤ 3 := (rationalRank_bound u A).trans (min_le_right _ _)
  have h₂ (A : Finset P) : rationalRank v A ≤ 3 := (rationalRank_bound v A).trans (min_le_right _ _)
  refine ⟨P,inferInstance,inferInstance,u,v,hn,hu,hv,?_,?_⟩
  · exact (integral_iff (I := Fin k) (n := Fintype.card P) h₁ h₂).mpr he
  · exact mt (integral_iff (I := Fin (k+1)) (n := Fintype.card P) h₁ h₂).mp hne

theorem integral_reconstruction [Nonempty I] (hr : RankAxioms r) (hs : RankAxioms s)
    (h₁ : r univ ≤ h) (h₂ : s univ ≤ h)
    (hg : bound (bases r).card ≤ Fintype.card I)
    (he : integral I n h r = integral I n h s) :
    Isomorphic r s :=
  reconstruct hr hs hg ((integral_iff (fun _ ↦ (hr.mono (subset_univ _)).trans h₁)
    (fun _ ↦ (hs.mono (subset_univ _)).trans h₂)).mp he)

/-- For a smooth very affine ambient variety of dimension d, supply
the signed complement Euler formula for the graph ML degrees.
The output is the finite-difference formula for the intersection. -/
theorem root_difference (d : ℕ) (weights counts : Finset E → ℤ)
    (hc : ∀ A, counts A = (-1:ℤ)^d * ∑ B : Finset E with Disjoint A B, weights B)
    (S : Finset E) :
    (∑ A ∈ S.powerset, (-1:ℤ)^(d+A.card) * counts A) =
      ∑ T : Finset E with S ⊆ T, weights T := by
  rw [← recover_intersections]
  apply sum_congr rfl
  intro A _
  rw [hc,pow_add,mul_mul_mul_comm,← mul_pow]
  simp

end DegreeInvariants.Overlap
