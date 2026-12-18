module

public import DegreeInvariants.Direct
public import DegreeInvariants.LiftSize
public import DegreeInvariants.Support

/-!
# The rank profile of the explicit lifted quotient

The only positivity assumption is that the generic system has a positive
number of torus points. The normalization at zero is itself a measured
rank. No input about components or ranks is required.
-/

@[expose] public section
noncomputable section
open Module
namespace DegreeInvariants.Sheets.Data

variable {F I : Type} [Field F] [CharZero F] [Fintype I] {J : I → Type}
  [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (D : Data F J)

theorem exists_rank (gen : D.generic) :
    ∃ r, ExactRank F D.Torus r := by
  have := D.presentation.finiteType
  obtain ⟨L,fl,E,ef,ea,e,sep⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod F D.Torus).mp (D.presentation.etale gen)
  let : Fintype L := Fintype.ofFinite _
  have finite (i : L) : FiniteDimensional F (E i) := by
    let π := (Pi.evalAlgHom F E i).comp e.toAlgHom
    exact (D.presentation.image π ((Function.surjective_eval i).comp e.surjective)).finite gen
  exact ⟨_, (multiplication_exact F E).transport e.symm⟩

/-- Actual multiplication rank, defined by its minimum decomposition length. -/
def profile (gen : D.generic) (h : ℕ) (w : ∀ i, J i → ℕ) : ℕ :=
  ((D.twist w h).exists_rank (D.twist_generic gen w h)).choose

theorem profile_spec (gen : D.generic) (h : ℕ) (w : ∀ i, J i → ℕ) :
    ExactRank (RatFunc F) (D.twist w h).Torus (D.profile gen h w) :=
  ((D.twist w h).exists_rank (D.twist_generic gen w h)).choose_spec

variable [IsAlgClosed F] {h : ℕ}

/-- All four tests and the gap, with N computed from the base root count. -/
theorem rank_tests (gen : D.generic) (pos : 0 < Nat.card D.Roots)
    (hh : 2 ≤ h) (w : ∀ i, J i → ℕ) :
    let N := h ^ Fintype.card I * Nat.card D.Roots
    ((∃ y, D.point w h RatFunc.C RatFunc.X y) ↔ D.rescalable w) ∧
    (Split (RatFunc F) (D.twist w h).Torus ↔ D.rescalable w) ∧
    (D.profile gen h w = N ↔ D.rescalable w) ∧
    (¬D.rescalable w → 3 * N ≤ 2 * D.profile gen h w) := by
  have hp : 0 < h := by omega
  have size := D.lift_size gen hp w
  have : Nontrivial (D.twist w h).Torus := nontrivial_of_finrank_pos
    (size.symm ▸ Nat.mul_pos (pow_pos hp (Fintype.card I)) pos :
      0 < finrank (RatFunc F) (D.twist w h).Torus)
  have alg := D.profile_spec gen h w
  obtain ⟨split,rank,gap⟩ := inverse_support_rank (w := w) gen hh
  rw [size] at rank gap
  refine ⟨direct_inverse_support gen hh,split,⟨fun e => rank.mp (e ▸ alg),fun hw => ?_⟩,
    fun hw => gap hw _ alg.1⟩
  exact le_antisymm (alg.2 _ (rank.mpr hw).1) ((rank.mpr hw).2 _ alg.1)

theorem rank_minimum (gen : D.generic) (pos : 0 < Nat.card D.Roots)
    (hh : 2 ≤ h) (w : ∀ i, J i → ℕ) :
    D.profile gen h w = D.profile gen h 0 ↔ D.rescalable w := by
  have zero : D.rescalable 0 := ⟨0,0,by simp⟩
  have base := (D.rank_tests gen pos hh 0).2.2.1.mpr zero
  rw [base]
  exact (D.rank_tests gen pos hh w).2.2.1

end DegreeInvariants.Sheets.Data
