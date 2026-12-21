module

public import DegreeInvariants.AffineParity
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Oddness of a generic affine covariance degree

Generic means that the distinct complex count holds on a nonempty
principal Zariski open subset of the real symmetric sample space.
Restrict its defining polynomial to a real line through the identity.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Affine
open Matrix Filter
open scoped Matrix.Norms.Frobenius Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Submodule ℝ (Mat ι)}

def evalAt (P : MvPolynomial (ι × ι) ℝ) (S : Mat ι) : ℝ :=
  MvPolynomial.aeval (fun ij ↦ S ij.1 ij.2) P

def GenericCount (L : Submodule ℝ (Mat ι)) (d : ℕ) : Prop :=
  ∃ P : MvPolynomial (ι × ι) ℝ,
   (∃ S : Mat ι, S.IsSymm ∧ evalAt P S ≠ 0) ∧
   ∀ S : Mat ι, S.IsSymm → evalAt P S ≠ 0 → Count L S d

def line (S : Mat ι) (t : ℝ) := 1 + t • (S-1)

open Polynomial in
omit [Fintype ι] in
theorem line_polynomial (P : MvPolynomial (ι × ι) ℝ) (S : Mat ι) :
    ∃ p : ℝ[X], ∀ t, p.eval t = evalAt P (line S t) := by
  let f : ι × ι → ℝ[X] := fun ij ↦
    C ((1 : Mat ι) ij.1 ij.2) + X * C ((S-1) ij.1 ij.2)
  refine ⟨MvPolynomial.aeval f P,fun t ↦ ?_⟩
  rw [← coe_aeval_eq_eval,MvPolynomial.comp_aeval_apply,evalAt]
  simp [f,line]

theorem generic_near {d : ℕ} (hd : GenericCount L d) {Q : Mat ι → Prop}
    (hq : ∀ᶠ S in 𝓝 (1 : Mat ι), Q S) :
    ∃ S : Mat ι, S.IsSymm ∧ Q S ∧ Count L S d := by
  obtain ⟨P,⟨A,ha,hp⟩,hc⟩ := hd
  obtain ⟨p,he⟩ := line_polynomial P A
  have hn : p ≠ 0 := by
    intro hz
    have h := he 1
    apply hp
    simpa [line,hz] using h.symm
  have ht : Tendsto (line A) (𝓝 0) (𝓝 (1 : Mat ι)) := by
    have h : Continuous (line A) := continuous_const.add (continuous_id.smul continuous_const)
    simpa [line] using h.continuousAt (x := 0) |>.tendsto
  have ho : {t | Q (line A t)} ∈ 𝓝 (0 : ℝ) := ht.eventually hq
  obtain ⟨t,hq',hnt⟩ := (infinite_of_mem_nhds (0:ℝ) ho).exists_notMem_finite
    (Polynomial.finite_setOfPred_isRoot hn)
  have hs : (line A t).IsSymm := isSymm_one.add ((ha.sub isSymm_one).smul _)
  refine ⟨line A t,hs,hq',hc _ hs ?_⟩
  exact fun hz ↦ hnt ((he t).trans hz)

/-- In identity coordinates, any generic distinct complex count
of the affine covariance score is odd. -/
theorem generic_odd (h : Symmetric L) {d : ℕ} (hd : GenericCount L d) : Odd d := by
  obtain ⟨_,_,hu,hc⟩ := generic_near hd (unique_real h)
  exact count_odd hu hc

end DegreeInvariants.Affine
