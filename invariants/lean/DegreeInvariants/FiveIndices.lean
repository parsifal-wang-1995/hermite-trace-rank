module

public import DegreeInvariants.ParabolaIndices
public import DegreeInvariants.TripleIndices
public import DegreeInvariants.FiveTraceRanks

/-!
# One covariance Hessian distribution recovers three critical counts

The separated experiment uses one fixed positive sample. The equality
is checked against the original six systems at their specified data.
It also holds as a polynomial identity on the full two-power transform
of the labelled rank function of the five forms.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open Finset

theorem separated_quot (b : Bool) : (separated b).Valid ((separated b).Quot ℝ) := by
  apply separated_ring
  have h : IsUnit (2:ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h' := h.map (algebraMap ℝ ((separated b).Quot ℝ))
  rw [map_ofNat] at h'
  exact h'

theorem all_real : Report (separated false) 17 17 17 ∧ Report (separated true) 13 13 13 := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact ⟨ParabolaRealProjection.certified.report (separated_quot _)
    (separated_valid _ _) (separated_valid _ _) ParabolaRealProjection.counts.1
      ParabolaRealProjection.counts.2 rfl,
    TripleRealProjection.certified.report (separated_quot _)
    (separated_valid _ _) (separated_valid _ _) TripleRealProjection.counts.1
      TripleRealProjection.counts.2 rfl⟩

/-- This polynomial uses the actual negative indices of real critical
points over the specified sample. It uses the full real domain. -/
def fromIndices (line : Bool) (x y : ℤ) : ℤ :=
  let m := (separated line).morseCount false
  m 0*x^3 + m 1*x^2*y + m 2*x*y^2

private def coeff (line : Bool) (i : ℕ) :=
  ∑ S : Finset Cone.Label, if Cone.linear line S = i then (-1:ℤ)^(3+S.card) else 0

private theorem coefficients :
    (coeff false 0,coeff false 1,coeff false 2,coeff false 3) = (-1,5,-10,6) ∧
    (coeff true 0,coeff true 1,coeff true 2,coeff true 3) = (-1,5,-9,5) := by
  decide +kernel

private theorem grouped (line : Bool) (b d : ℕ) :
    Cone.critical (Cone.linear line) b d =
      coeff line 0*b^3 + coeff line 1*(d:ℤ)*b^2 +
      coeff line 2*(d:ℤ)^2*b + coeff line 3*(d:ℤ)^3 := by
  simp only [Cone.critical,coeff,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  have hl : ∀ l S, Cone.linear l S ≤ 3 := by decide +kernel
  have hb := hl line S
  generalize Cone.linear line S = k at *
  interval_cases k <;> norm_num

theorem index_polynomial (line : Bool) (b d : ℕ) :
    fromIndices line ((d:ℤ)-b) b = Cone.critical (Cone.linear line) b d := by
  rw [grouped]
  obtain ⟨c,z⟩ := coefficients
  simp only [Prod.mk.injEq] at c z
  obtain ⟨h0,h1,h2,_⟩ := ParabolaIndices.indices
  obtain ⟨g0,g1,g2,_⟩ := TripleIndices.indices
  cases line <;>
    simp only [fromIndices,h0,h1,h2,g0,g1,g2,c.1,c.2.1,c.2.2.1,c.2.2.2,
      z.1,z.2.1,z.2.2.1,z.2.2.2] <;> push_cast <;> ring

theorem from_hessian (line : Bool) (j : ℕ) (hj : j ≤ 2) :
    fromIndices line 1 j = (Nat.card ((experiment line j).Solutions ℂ) : ℤ) := by
  rw [← three_fixed line j hj,← index_polynomial]
  simp

theorem from_action {O : Type} [CommRing O] {g : Diagonal.Integral O} {t z : O}
    (p : Diagonal.Laws g z) (h : Cone.Half g t) (line : Bool) (b d : ℕ) :
    Cone.critical (Cone.recover (Cone.square p t line)) b d =
      fromIndices line ((d:ℤ)-b) b := by
  rw [index_polynomial,Cone.recovered_rank p h,funext (Cone.ranks line)]

end DegreeInvariants.Eliminant
