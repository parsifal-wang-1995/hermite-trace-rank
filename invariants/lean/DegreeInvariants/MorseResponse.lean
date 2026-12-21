module

public import DegreeInvariants.MorseTensor
public import DegreeInvariants.MorsePolynomial
public import DegreeInvariants.DiagonalRules

/-!
# A direct sum of sample times covariance matrices with one label per sheet

The analytic input is the separated-sample order and multiplicity rule
for the coordinates of the critical points. The value of the tensor
then follows from the two adjacent-site and direct sum rules.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal Diagonal Three

variable {n : ℕ} {O : Type} [CommRing O] {g : Integral O} {z : O}
  {J K : Type} [Fintype J] [Fintype K] {r s : Finset (Fin n) → ℕ}

/-- The formal orders supplied by the local analysis of the score equations. -/
structure Experiment (g : Integral O) (J : Type) [Fintype J] (r : Finset (Fin n) → ℕ) where
  sample : Fin n → O
  covariance : J → Fin n → O
  first : J → Fin n → Fin n
  sample_order : ∀ i, g.val (sample i) = Real.exp (-2) ^ weight i
  order : ∀ j i, g.val (covariance j i) = Real.exp (-2) ^ weight (first j i)
  frequency : (univ : Finset J).val.map first = sheets r univ

namespace Experiment
variable (a : Experiment g J r)

def entry (j : J) : Option (Fin n) → O
  | none => 1
  | some i => a.sample i * a.covariance j i

def tensor := blocks (fun j ↦ leftDiag (a.entry j) ())

def readout (p : Laws g z) := Real.sqrt (p.val a.tensor)

theorem block (j : J) :
    Real.sqrt (∑ i, g.val (a.entry j i)) = blockValue univ (Real.exp (-2)) (a.first j) := by
  rw [Fintype.sum_option,blockValue]
  simp only [entry,g.one,g.mul,a.sample_order,a.order,pow_add]

theorem reading (p : Laws g z) : a.readout p = midpoint r := by
  rw [readout,tensor,p.diagonal_price,midpoint,observe,← a.frequency,Multiset.map_map]
  simp_rw [a.block]
  rfl

theorem recover (p : Laws g z) (b : Experiment g K s) (hr : RankAxioms r) (hl : Loopless r)
    (hs : RankAxioms s) (ht : Loopless s) :
    a.readout p = b.readout p ↔ r = s := by
  rw [a.reading,b.reading,inverse hr hl hs ht]

theorem degree (hr : RankAxioms r) (a : Experiment g J r) :
    (Fintype.card J : ℤ) = Morse.degree 1 1 r univ := by
  have h := count hr univ
  rw [← a.frequency,Multiset.card_map] at h
  exact h

theorem polar_sum {R : Type} [CommRing R] (hr : RankAxioms r) (x : R) :
    ∑ j, (2:R)^(r univ - levels univ (a.first j)) *
        x^(r univ - levels univ (a.first j)) =
      Morse.degree 1 (2*x) r univ := by
  have h := polar x hr univ
  rw [← a.frequency,Multiset.map_map] at h
  exact h

end Experiment
end DegreeInvariants.Morse
