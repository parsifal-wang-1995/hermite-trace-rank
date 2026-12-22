module

public import ATG.Weighted

/-!
# Interchanging successive row and column spaces

Use an upward closed set of rows A and a downward closed set of columns B.
Take the elements supported on rows A and project onto columns B. Counting
the dimension of this one space by rows and then by columns yields the
inequality for a pair of levels. Sum it against the two nonnegative gaps.
-/

@[expose] public section
noncomputable section

namespace ATG
open Finset
open scoped Classical
variable {K : Type*} [Field K] {I J D : Type*} [LinearOrder I]

theorem suffix_layer (S : Space K D) (g : I × J ≃ D) (A : I → Prop)
    (up : ∀ i, A i → ∀ k, i ≤ k → A k) {i : I} (hi : A i) :
    layer S g i ≤ layer (rows S g A) g i := by
  intro y hy
  obtain ⟨x,hx,hz,hxy⟩ := (mem_layer _ _ _ _).mp hy
  refine (mem_layer _ _ _ _).mpr ⟨x, (mem_rows _ _ _ _).mpr ⟨hx, ?_⟩, hz,hxy⟩
  exact fun k hk ↦ hz k (lt_of_not_ge (fun h ↦ hk (up i hi k h)))

variable [LinearOrder J] [Fintype I] [Fintype J] [Fintype D]

theorem rectangle (S : Space K D) (g : I × J ≃ D) (A : I → Prop) (B : J → Prop)
    (up : ∀ i, A i → ∀ k, i ≤ k → A k) (down : ∀ j, B j → ∀ k, k ≤ j → B k) :
    (∑ i, if A i then dim (proj (layer S g i) B) else 0) ≤
    (∑ j, if B j then dim (keep (layer S (flip g) j) A) else 0) := by
  let T := rows S g A
  let P := fun d ↦ B ((flip g).symm d).1
  apply le_trans (b := dim (proj T P))
  · rw [total_layers _ g]
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      apply dim_mono
      have h := layer_proj T g i P
      have eq : (fun j ↦ P (g (i,j))) = B := by
        funext j
        change B (g.symm (g (i,j))).2 = B j
        rw [g.symm_apply_apply]
      rw [eq] at h
      exact le_trans (Submodule.map_mono (suffix_layer S g A up hi)) h
    · exact dim_nonneg _
  · rw [show dim (proj T P) = _ from proj_prefix T (flip g) B down]
    apply sum_le_sum
    intro j _
    split
    · apply dim_mono
      have h := layer_keep S (flip g) j (fun d ↦ A (g.symm d).1)
      have he : (fun i ↦ A (g.symm (flip g (j,i))).1) = A := by
        funext i
        change A (g.symm (g (i,j))).1 = A i
        rw [g.symm_apply_apply]
      rw [he] at h
      exact h
    · exact le_rfl

theorem interchange (S : Space K D) (g : I × J ≃ D) (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (up : Monotone p) (down : Antitone q) :
    (∑ i, p i * high q (layer S g i)) ≤ ∑ j, q j * low p (layer S (flip g) j) := by
  have point (a b : ℝ) :=
    rectangle S g (fun i ↦ a ≤ p i) (fun j ↦ b ≤ q j)
      (fun _ h _ h' ↦ h.trans (up h')) (fun _ h _ h' ↦ h.trans (down h'))
  let L := fun a b ↦ ∑ i, if a ≤ p i then dim (proj (layer S g i) (fun j ↦ b ≤ q j)) else 0
  let R := fun a b ↦ ∑ j, if b ≤ q j then dim (keep (layer S (flip g) j) (fun i ↦ a ≤ p i)) else 0
  have h : (∑ b ∈ levels q, gap q b * ∑ a ∈ levels p, gap p a * L a b) ≤
      ∑ a ∈ levels p, gap p a * ∑ b ∈ levels q, gap q b * R a b := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (point a b) (gap_nonneg q b hb)) (gap_nonneg p a ha)
  have eqL (b : ℝ) : (∑ a ∈ levels p, gap p a * L a b) =
      ∑ i, p i * dim (proj (layer S g i) (fun j ↦ b ≤ q j)) :=
    threshold_sum p hp p (fun i ↦ ⟨i,rfl⟩) _
  have eqR (a : ℝ) : (∑ b ∈ levels q, gap q b * R a b) =
      ∑ j, q j * dim (keep (layer S (flip g) j) (fun i ↦ a ≤ p i)) :=
    threshold_sum q hq q (fun j ↦ ⟨j,rfl⟩) _
  simp only [eqL, eqR, mul_sum] at h
  rw [sum_comm, sum_comm (s := levels p)] at h
  simpa only [high, low, mul_sum, mul_left_comm] using h

end ATG
