module

public import DegreeInvariants.Restriction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# From rectangular matrices to restriction weights

We use the nonarchimedean gauge on the integral ring. The determinant
maximum allows repeated rows, which contribute zero. This also covers a
matrix with fewer rows than columns.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Restriction
open Finset Matrix

variable {O K I J : Type*} [CommRing O] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Only the consequences of the integral nonarchimedean norm needed here. -/
structure Gauge (O K : Type*) [CommRing O] [Field K] [LinearOrder K] where
  val : O → K
  zero : val 0 = 0
  one : val 1 = 1
  nonneg : ∀ c, 0 ≤ val c
  mul_le : ∀ x y, val (x * y) ≤ val y
  add_le : ∀ x y, val (x + y) ≤ max (val x) (val y)

variable (g : Gauge O K)

omit [IsStrictOrderedRing K] in
theorem Gauge.sum_bound {ι : Type*} (u : Finset ι) (f : ι → O) {b : K} (hb : 0 ≤ b)
    (h : ∀ i ∈ u, g.val (f i) ≤ b) : g.val (∑ i ∈ u, f i) ≤ b := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa [g.zero] using hb
  | @insert i u hi ih =>
    rw [sum_insert hi]
    exact (g.add_le _ _).trans (max_le (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj))))

variable [DecidableEq J] [Fintype I] [Nonempty I]
variable (V : Matrix I J O)

/-- A square matrix whose columns are all the labels in S. -/
def minorValue (S : Finset J) (f : ↥S → I) : K :=
  g.val (V.submatrix f (fun j : ↥S => j.val)).det

def weight (S : Finset J) : K :=
  by classical exact univ.sup' univ_nonempty (minorValue g V S)

omit [IsStrictOrderedRing K] in
theorem weight_nonneg (S : Finset J) : 0 ≤ weight g V S := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  exact le_trans (g.nonneg _) (le_sup' (minorValue g V S) (mem_univ (fun _ => i)))

omit [IsStrictOrderedRing K] in
theorem weight_empty : weight g V ∅ = 1 := by
  classical
  refine le_antisymm (sup'_le _ _ (fun f _ => ?_)) ?_
  · simp [minorValue, det_isEmpty, g.one]
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact le_trans (by simp [minorValue, det_isEmpty, g.one])
      (le_sup' (minorValue g V ∅) (mem_univ (fun _ => i)))

omit [IsStrictOrderedRing K] in
theorem minor_bound {S : Finset J} {D : Type*} [Fintype D] [DecidableEq D]
    (f : D → I) (e : D ≃ ↥S) :
    g.val (V.submatrix f (fun j => (e j).val)).det ≤ weight g V S := by
  classical
  refine le_trans ?_ (le_sup' (minorValue g V S) (mem_univ (f ∘ e.symm)))
  unfold minorValue
  rw [← det_submatrix_equiv_self e, submatrix_submatrix]
  simp [Function.comp_def]

omit [IsStrictOrderedRing K] in
theorem weight_erase {S : Finset J} {j : J} (hj : j ∈ S) :
    weight g V S ≤ weight g V (S.erase j) := by
  classical
  apply sup'_le
  intro f _
  let n := S.card - 1
  have hn : S.card = n + 1 := (Nat.sub_add_cancel (card_pos.mpr ⟨j,hj⟩)).symm
  let e : Fin (n + 1) ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hn)).symm
  let b := e.symm ⟨j,hj⟩
  let c : Fin n → ↥(S.erase j) := fun i => ⟨(e (b.succAbove i)).val, mem_erase.mpr ⟨by
    intro h
    have he : e (b.succAbove i) = (⟨j,hj⟩ : ↥S) := Subtype.ext h
    exact b.succAbove_ne i ((e.eq_symm_apply).mpr he), (e (b.succAbove i)).property⟩⟩
  have hc : Function.Bijective c := by
    apply (Fintype.bijective_iff_injective_and_card c).mpr
    refine ⟨fun i k h => Fin.succAbove_right_injective (p := b)
      (e.injective (Subtype.ext (congrArg (fun z : ↥(S.erase j) => z.val) h))), ?_⟩
    simp [n,card_erase_of_mem hj]
  let e' := Equiv.ofBijective c hc
  unfold minorValue
  rw [← det_submatrix_equiv_self e, det_succ_column _ b]
  apply g.sum_bound _ _ (weight_nonneg _ _ _)
  intro i _
  exact (g.mul_le _ _).trans (minor_bound g V (f ∘ e ∘ i.succAbove) e')

omit [IsStrictOrderedRing K] in
theorem weight_valid : Valid (weight g V) := by
  classical
  refine ⟨weight_empty g V, weight_nonneg g V, ?_⟩
  intro S T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hs
    by_cases e : S = T
    · rw [e]
    obtain ⟨j,hj,hn⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hs,e⟩)
    exact (weight_erase g V hj).trans (ih _ (erase_ssubset hj) (subset_erase.mpr ⟨hs,hn⟩))

/-- Matrices may have different row types. The common labels and price
families are the data that must be matched. -/
theorem matrix_hierarchy {I' : Type*} [Fintype I'] [Nonempty I'] (W : Matrix I' J O)
    (D : Finset J → Set (J → K)) (x y : Finset J → K) (k : ℕ)
    (hp : ∀ S, S.Nonempty → S.card ≤ k → Admissible S (D S))
    (hx : ∀ S, S.Nonempty → S.card ≤ k → Reads (weight g V) S (D S) (x S))
    (hy : ∀ S, S.Nonempty → S.card ≤ k → Reads (weight g W) S (D S) (y S)) :
    (∀ S, S.Nonempty → S.card ≤ k → x S = y S) ↔
      (∀ S : Finset J, S.card ≤ k → weight g V S = weight g W S) :=
  hierarchy (weight_valid g V) (weight_valid g W) D x y k hp hx hy

end DegreeInvariants.Restriction
