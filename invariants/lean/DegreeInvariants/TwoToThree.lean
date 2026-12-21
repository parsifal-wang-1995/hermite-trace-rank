module

public import DegreeInvariants.ShiftedPairs

/-!
# A three-site value from ordinary two-site observations

The input consists of one pair value at every allowed vector of
integer heights. The prefix convention is used, with each column
kept at its highest chosen level. The two functionals need not be
the same. They must use the same integral norm.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Three Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J]
  [DecidableEq J] {g : Integral O} {V : Matrix I J O} {z z' t : O}
  {m : J → ℝ} {Q : ℝ} {D : ℕ}

def pairScore (r : Laws g z') (V : Matrix I J O) (t : O)
    (Q : ℝ) (K : ℤ) (m : J → ℝ) (α : ℝ) (k : J → ℤ) :=
  Q^K * pair r (moved V t K k) + ∑ i, α*Q*m i/Q^(k i)

/-- The central threshold expressed entirely in terms of shifted
pair values. At equality the smaller level is taken. -/
def pairSlope (r : Laws g z') (V : Matrix I J O) (t : O)
    (Q : ℝ) (K : ℤ) (m : J → ℝ) (i : J) :=
  sInf {α | 0 < α ∧ ∀ k, allowed K k →
    (∀ l, allowed K l → pairScore r V t Q K m α k ≤ pairScore r V t Q K m α l) →
    1 ≤ k i}

theorem pair_slope (r : Laws g z') (V : Matrix I J O) (ht : g.val t = Q⁻¹)
    (hq : 1 < Q) (D : ℕ) (m : J → ℝ) (i : J) :
    pairSlope r V t Q (radius J D) m i = transition g V Q D m i := by
  have e (α : ℝ) (k) (hk : allowed (radius J D) k) :
      pairScore r V t Q (radius J D) m α k = score g V Q m α k := by
    rw [pairScore,shifted r V ht hq hk]
    rfl
  unfold pairSlope transition aboveZero
  apply congrArg sInf
  ext α
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  exact forall_congr' fun k ↦ forall_congr' fun hk ↦ imp_congr_left
    (forall_congr' fun l ↦ forall_congr' fun hl ↦ by rw [e α k hk,e α l hl])

variable [Nonempty J]

theorem from_pair_values (p : Laws g z) (r : Laws g z')
    (depth : Depth g V (Q^D)) (ht : g.val t = Q⁻¹) (hq : 1 < Q)
    (hg : discrete g Q) (hn : ∀ j, ∃ i, V i j ≠ 0) :
    Real.sqrt (p.val (copy V)) =
      ∑ i, Real.sqrt (pairSlope r V t Q (radius J D) (fun _ ↦ 1) i) := by
  simp only [pair_slope r V ht hq,midpoint p depth hq hg hn]

theorem repeated_from_pairs (p : Laws g z) (r : Laws g z')
    (depth : Depth g V (Q^D)) (ht : g.val t = Q⁻¹) (hq : 1 < Q)
    (hg : discrete g Q) (hn : ∀ j, ∃ i, V i j ≠ 0)
    (a : J → ℕ) (ha : ∀ i, 0 < a i) :
    Real.sqrt (p.val (copy (spread V a))) =
      ∑ i, (a i:ℝ) * Real.sqrt (pairSlope r V t Q (radius J D) (fun j ↦ (a j:ℝ)) i) := by
  simp only [pair_slope r V ht hq,repeated_midpoint p depth hq hg hn a ha]

/-- The finite powerset gives a bound even when one is not supplied. -/
theorem depth_exists (g : Integral O) (V : Matrix I J O) (hq : 1 < Q) :
    ∃ D : ℕ, Depth g V (Q^D) := by
  classical
  let w := Restriction.weight g.toGauge V
  let loss (p : Finset J × J) := w p.1 / w (insert p.2 p.1)
  obtain ⟨p,_,he⟩ := exists_max_image univ loss univ_nonempty
  obtain ⟨D,hd⟩ := pow_unbounded_of_one_lt (loss p) hq
  exact ⟨D,fun S j hj ↦ (div_le_iff₀ hj).mp
    ((he (S,j) (mem_univ _)).trans hd.le)⟩

end DegreeInvariants.Grid
