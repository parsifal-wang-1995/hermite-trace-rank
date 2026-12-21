module

public import DegreeInvariants.IngletonCap
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring

/-!
# The Ingleton inequality survives convolution with a modular charge

The minimum is the operation used to pass from the matrix cost to
the optimized three-site values, before grouping the copies of an
original label. We also record how a positive summand detects equality.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Ingleton
open Finset

variable {J : Type*} [DecidableEq J] {r : Finset J → ℝ} {t : J → ℝ}

def dropCost (r : Finset J → ℝ) (t : J → ℝ) (D X : Finset J) : ℝ :=
  D.powerset.inf' (powerset_nonempty _) (fun A ↦ r (X \ A) + ∑ i ∈ A, t i)

theorem drop_le (r : Finset J → ℝ) (t : J → ℝ) (X : Finset J) {A D : Finset J} (ha : A ⊆ D) :
    dropCost r t D X ≤ r (X \ A) + ∑ i ∈ A, t i :=
  inf'_le (fun B ↦ r (X \ B) + ∑ i ∈ B, t i) (mem_powerset.mpr ha)

theorem attained (r : Finset J → ℝ) (t : J → ℝ) (X D : Finset J) :
    ∃ A ⊆ D, dropCost r t D X = r (X \ A) + ∑ i ∈ A, t i := by
  obtain ⟨A,hA,e⟩ := exists_mem_eq_inf' (powerset_nonempty D)
    (fun B ↦ r (X \ B) + ∑ i ∈ B, t i)
  exact ⟨A,mem_powerset.mp hA,e⟩

theorem remove_insert (e : J) (X A : Finset J) :
    X \ insert e A = X.erase e \ A := by
  ext x
  simp
  tauto

theorem drop_insert (r : Finset J → ℝ) (t : J → ℝ) {e : J} {D : Finset J}
    (he : e ∉ D) : dropCost r t (insert e D) = cap e (t e) (dropCost r t D) := by
  funext X
  rw [cap]
  apply le_antisymm
  · apply le_min
    · obtain ⟨A,hA,h⟩ := attained r t X D
      rw [h]
      exact drop_le _ _ _ (hA.trans (subset_insert _ _))
    obtain ⟨A,hA,h⟩ := attained r t (X.erase e) D
    have hx := drop_le r t X (insert_subset_insert e hA)
    rw [remove_insert,sum_insert (fun h ↦ he (hA h))] at hx
    rw [h]
    linarith only [hx]
  obtain ⟨A,hA,h⟩ := attained r t X (insert e D)
  rw [h]
  by_cases hx : e ∈ A
  · have hi : A.erase e ⊆ D := by
      intro j hj
      exact (mem_insert.mp (hA (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    refine le_trans (min_le_right _ _) ((add_le_add_left (drop_le r t (X.erase e) hi) (t e)).trans ?_)
    rw [← remove_insert,insert_erase hx,add_assoc,sum_erase_add _ _ hx]
  have hi : A ⊆ D := fun _ hj ↦ (mem_insert.mp (hA hj)).resolve_left
    (fun eq ↦ hx (eq ▸ hj))
  exact le_trans (min_le_left _ _) (drop_le r t X hi)

theorem drop_preserves (hr : Good r) (ht : ∀ j, 0 ≤ t j) (D : Finset J) :
    Good (dropCost r t D) := by
  induction D using Finset.induction_on with
  | empty =>
    have h : dropCost r t ∅ = r := by
      funext X
      obtain ⟨A,hA,h⟩ := attained r t X ∅
      simpa [Subset.antisymm hA (empty_subset _)] using h
    rwa [h]
  | @insert e D he ih =>
    rw [drop_insert _ _ he]
    exact cap_preserves ih _ (ht _)

def convolution (r : Finset J → ℝ) (t : J → ℝ) (X : Finset J) :=
  dropCost r t X X

theorem convolution_eq (ht : ∀ j, 0 ≤ t j) (r : Finset J → ℝ) {D X : Finset J}
    (hX : X ⊆ D) : convolution r t X = dropCost r t D X := by
  unfold convolution
  apply le_antisymm
  · obtain ⟨A,_,h⟩ := attained r t X D
    rw [h]
    refine (drop_le r t X (inter_subset_right (s₁ := A) (s₂ := X))).trans ?_
    have he : X \ (A ∩ X) = X \ A := by ext x; simp
    rw [he]
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun i _ _ ↦ ht i)) _
  obtain ⟨A,hA,h⟩ := attained r t X X
  rw [h]
  exact drop_le r t X (hA.trans hX)

/-- All four sets are arbitrary, including non-disjoint groups. -/
theorem modular_convolution [Fintype J] (hr : Good r) (ht : ∀ j, 0 ≤ t j) :
    Good (convolution r t) := by
  have he : convolution r t = dropCost r t univ := funext fun X ↦
    convolution_eq ht r (subset_univ X)
  rw [he]
  exact drop_preserves hr ht univ

omit [DecidableEq J] in
theorem strict_part {L : Type*} [Lattice L] {f g : L → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Good f) (hg : Good g) {a b d e : L}
    (h : slack (fun x ↦ c*f x + g x) a b d e = 0) : slack f a b d e = 0 := by
  have he : slack (fun x ↦ c*f x + g x) a b d e =
      c * slack f a b d e + slack g a b d e := by unfold slack; ring
  rw [he] at h
  exact le_antisymm (le_of_mul_le_mul_left (by linarith [hg.ing a b d e]) hc) (hf.ing a b d e)

end DegreeInvariants.Ingleton
