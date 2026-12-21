module

public import DegreeInvariants.MinorWeights
public import DegreeInvariants.FiniteCertificate
public import DegreeInvariants.SlopeProfile
public import DegreeInvariants.Graded
public import DegreeInvariants.ChainRecovery
public import DegreeInvariants.BlockPaths

/-!
# Proof entry point for the restriction and chain hierarchies

The seven main families of statements are collected in Check.lean.
This file combines the finite certificate and inverse theorem on a
common set of column labels. A certificate on every nonempty set
assumes zero columns have already been deleted.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Restriction
open Finset

variable {J : Type*} [DecidableEq J]

def Certified (w : Finset J → ℝ) (S : Finset J) (z : J → ℝ) : Prop :=
  Positive S z ∧ Exchange w S z ∧ Covers w S z ∧ trial w S z = (∑ i ∈ S, z i) ∧
  ∀ k ∈ range S.card, 0 ≤ gap w S z k

/-- A comparison theorem whose hypotheses are finite inequalities and
identities, with no variational oracle as an additional assumption. -/
theorem certified_hierarchy (k : ℕ) {w v : Finset J → ℝ}
    (hw : Valid w) (hv : Valid v)
    (x y : Finset J → J → ℝ)
    (hx : ∀ S, S.Nonempty → S.card ≤ k → Certified w S (x S))
    (hy : ∀ S, S.Nonempty → S.card ≤ k → Certified v S (y S)) :
    (∀ S, S.Nonempty → S.card ≤ k → (∑ i ∈ S, x S i) = ∑ i ∈ S, y S i) ↔
      (∀ S : Finset J, S.card ≤ k → w S = v S) := by
  have he := hierarchy hw hv simplex (fun S => (∑ i ∈ S, x S i)^2)
    (fun S => (∑ i ∈ S, y S i)^2) k (fun _ hs _ => simplex_admissible hs)
    (fun S hs hk => by
      obtain ⟨p,e,c,t,g⟩ := hx S hs hk
      exact finite_certificate hw hs p e c t g)
    (fun S hs hk => by
      obtain ⟨p,e,c,t,g⟩ := hy S hs hk
      exact finite_certificate hv hs p e c t g)
  rw [← he]
  constructor
  · exact fun h S hs hk => congrArg (fun a : ℝ => a^2) (h S hs hk)
  intro h S hs hk
  have ha : 0 < ∑ i ∈ S, x S i := sum_pos (hx S hs hk).1 hs
  have hb : 0 < ∑ i ∈ S, y S i := sum_pos (hy S hs hk).1 hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h S hs hk) with same|opp
  · exact same
  linarith

end DegreeInvariants.Restriction
