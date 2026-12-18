module

public import DegreeInvariants.Factors
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Direct inverse support theorem

The theorem below is about the actual multiplication law on the Laurent
quotient. Its only size condition is that the quotient is nontrivial.
It neither assumes a formula for the number of components nor appeals
to a numerical rank oracle. BKK supplies the dimension in the paper.
-/

@[expose] public section
noncomputable section
open Module
namespace DegreeInvariants.Sheets
variable {F I : Type} [Field F] [CharZero F] [IsAlgClosed F] [Fintype I]
  {J : I → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {D : Data F J} {w : ∀ i, J i → ℕ} {h : ℕ}

theorem Generated.split_or_gap {A : Type} [CommRing A] [Algebra (RatFunc F) A]
    {y u : I → A} (a : Generated (D.twist w h) y u) (gen : D.generic) (hh : 2 ≤ h) :
    (D.rescalable w ∧ Split (RatFunc F) A) ∨
    (¬D.rescalable w ∧ ∀ r, HasAlgorithm (RatFunc F) A r →
      3 * finrank (RatFunc F) A ≤ 2*r) := by
  classical
  have gen' := D.twist_generic gen w h
  have := a.finiteType
  obtain ⟨L,fl,E,ef,ea,e,_⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod (RatFunc F) A).mp (a.etale gen')
  let : Fintype L := Fintype.ofFinite _
  let π := fun i => (Pi.evalAlgHom (RatFunc F) E i).comp e.toAlgHom
  have proj (i : L) : Function.Surjective (π i) :=
    (Function.surjective_eval i).comp e.surjective
  have factors (i : L) := a.image (π i) (proj i)
  have one (i : L) := (factors i).degree_one gen hh
  have : ∀ i, FiniteDimensional (RatFunc F) (E i) := fun i => (factors i).finite gen'
  by_cases hw : D.rescalable w
  · have rank (i : L) := (one i).mpr hw
    have n : finrank (RatFunc F) A = Fintype.card L := by
      rw [e.toLinearEquiv.finrank_eq, finrank_pi_fintype]
      simp [rank]
    let g := fun i => Classical.choice (nonempty_algEquiv_iff_finrank_eq_one.mpr (rank i))
    let t := Fintype.equivFinOfCardEq n.symm
    let b := e.trans (AlgEquiv.piCongrRight (fun i => (g i).symm))
    exact .inl ⟨hw,⟨b.trans (AlgEquiv.piCongrLeft' (RatFunc F) (fun _ => RatFunc F) t)⟩⟩
  refine .inr ⟨hw,fun r alg => ?_⟩
  rw [e.toLinearEquiv.finrank_eq]
  exact nonsplit_gap (alg.transport e) fun i hi => hw ((one i).mp hi)

namespace Data

omit [IsAlgClosed F] in
theorem rational_of_split [Nontrivial (D.twist w h).Torus] (gen : D.generic)
    (s : Split (RatFunc F) (D.twist w h).Torus) :
    ∃ y, D.point w h RatFunc.C RatFunc.X y := by
  let A := (D.twist w h).Torus
  have : FiniteDimensional (RatFunc F) A :=
    (D.twist w h).presentation.finite (D.twist_generic gen w h)
  obtain ⟨e⟩ := s
  let t : Fin (finrank (RatFunc F) A) := ⟨0,finrank_pos⟩
  let π := (Pi.evalAlgHom (RatFunc F) (fun _ => RatFunc F) t).comp e.toAlgHom
  have a := (D.twist w h).presentation.image π ((Function.surjective_eval t).comp e.surjective)
  exact ⟨_, a.point_of_field⟩

/-- The rational-sheet test of Theorem A for any h ≥ 2. -/
theorem direct_inverse_support [Nontrivial (D.twist w h).Torus]
    (gen : D.generic) (hh : 2 ≤ h) :
    (∃ y, D.point w h RatFunc.C RatFunc.X y) ↔ D.rescalable w := by
  constructor
  · rintro ⟨y,sol⟩
    exact sol.rational gen hh
  · intro hw
    exact rational_of_split gen
      (((D.twist w h).presentation.split_or_gap gen hh).resolve_right fun e => e.1 hw).2

/-- Splitting, the minimum-rank test, and the gap for all algorithms. -/
theorem inverse_support_rank [Nontrivial (D.twist w h).Torus]
    (gen : D.generic) (hh : 2 ≤ h) :
    let A := (D.twist w h).Torus
    let N := finrank (RatFunc F) A
    (Split (RatFunc F) A ↔ D.rescalable w) ∧
    (ExactRank (RatFunc F) A N ↔ D.rescalable w) ∧
    (¬D.rescalable w → ∀ r, HasAlgorithm (RatFunc F) A r → 3*N ≤ 2*r) := by
  let A := (D.twist w h).Torus
  have : FiniteDimensional (RatFunc F) A :=
    (D.twist w h).presentation.finite (D.twist_generic gen w h)
  rcases (D.twist w h).presentation.split_or_gap gen hh with ⟨hw,split⟩ | ⟨hw,gap⟩
  · exact ⟨iff_of_true split hw,iff_of_true split.rank hw,fun h => (h hw).elim⟩
  have impossible : ¬ ExactRank (RatFunc F) A (finrank (RatFunc F) A) := by
    intro alg
    have lower := gap _ alg.1
    change 3 * finrank (RatFunc F) A ≤ 2 * finrank (RatFunc F) A at lower
    have pos : 0 < finrank (RatFunc F) A := finrank_pos
    omega
  exact ⟨iff_of_false (fun s => impossible s.rank) hw,iff_of_false impossible hw, fun _ => gap⟩

end Data
end DegreeInvariants.Sheets
