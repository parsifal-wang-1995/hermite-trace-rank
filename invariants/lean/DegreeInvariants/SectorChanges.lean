module

public import DegreeInvariants.AdaptiveWalls

/-!
# A bound on changes of branch quotas under a common shift

At each fixed column count k the second quota minimizes an affine
family. It increases weakly in the shift of the second branch. The
total available increase over all k is the product of the two sizes.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Adaptive
open Finset

theorem quota {x y p q : ℝ} (h : x < y) {i j : ℕ}
    (hi : p-i*x ≤ q-j*x) (hj : q-j*y ≤ p-i*y) : i ≤ j := by
  by_contra! s
  have h' : (j:ℝ) < i := by exact_mod_cast s
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]

def floorSum (e f : ℕ) := ∑ k ∈ range (e+f), (k-e)

def topSum (e f : ℕ) := ∑ k ∈ range (e+f), min k f

theorem width (e f : ℕ) : topSum e f = floorSum e f + e*f := by
  have h₁ : floorSum e f = ∑ k ∈ range f, k := by
    unfold floorSum
    rw [sum_range_add]
    have x : ∑ k ∈ range e, (k-e) = 0 := by
      apply sum_eq_zero
      exact fun k hk ↦ Nat.sub_eq_zero_of_le (mem_range.mp hk).le
    simp [x]
  rw [h₁]
  unfold topSum
  rw [Nat.add_comm e f,sum_range_add]
  have x : ∑ k ∈ range f, min k f = ∑ k ∈ range f, k :=
    sum_congr rfl fun k hk ↦ min_eq_left (mem_range.mp hk).le
  have y : ∑ k ∈ range e, min (f+k) f = e*f := by
    simp
  rw [x,y]

def score (e f : ℕ) (Q : ℕ → ℕ) := ∑ k ∈ range (e+f), Q k

theorem changes {e f m : ℕ} (Q : ℕ → ℕ → ℕ)
    (hl : ∀ k < e+f, k-e ≤ Q 0 k) (hu : ∀ k < e+f, Q m k ≤ min k f)
    (hs : ∀ i < m, ∀ k < e+f, Q i k ≤ Q (i+1) k)
    (hd : ∀ i < m, ∃ k < e+f, Q i k < Q (i+1) k) :
    m ≤ e*f := by
  have lo : floorSum e f ≤ score e f (Q 0) :=
    sum_le_sum (fun k hk ↦ hl _ (mem_range.mp hk))
  have up : score e f (Q m) ≤ topSum e f :=
    sum_le_sum (fun k hk ↦ hu _ (mem_range.mp hk))
  rw [width] at up
  have step (i : ℕ) (hi : i < m) : score e f (Q i) < score e f (Q (i+1)) := by
    obtain ⟨k,hk,hk'⟩ := hd i hi
    exact sum_lt_sum (fun j hj ↦ hs i hi j (mem_range.mp hj)) ⟨k,mem_range.mpr hk,hk'⟩
  have many (i : ℕ) (hi : i ≤ m) : score e f (Q 0) + i ≤ score e f (Q i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have g := ih (by omega)
      have t := step i hi
      omega
  have := many m le_rfl
  omega

end DegreeInvariants.Adaptive
