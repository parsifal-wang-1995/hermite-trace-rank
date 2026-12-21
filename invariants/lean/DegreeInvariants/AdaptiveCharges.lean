module

public import DegreeInvariants.OddMoments

/-!
# Adaptive recovery by total deficit and maximal index

After locating the support and fixing a zero outside it, one maximal
coordinate determines the whole deficit by truncation against known
caps. Its value is uniquely determined by the total. This bounds the
candidate list before prefix queries.
-/

@[expose] public section
namespace DegreeInvariants.Conductor.Splits

variable {I : Type*} {w : Offset I} {b z : I → ℝ}

def deficit (z : I → ℝ) (c : ℝ) (b : I → ℝ) (i : I) := z i+c-b i

theorem truncate {c : ℝ} (hb : Feasible w b) (hz : Feasible w z)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (positive : 0 < deficit z c b i) (atZero : deficit z c b j = 0)
    (lower : 0 ≤ deficit z c b k) (upper : deficit z c b k ≤ deficit z c b i) :
    deficit z c b k = min (deficit z c b i)
      (z k-w i j k k-(z j-w i j k j)) := by
  have P := hb i j k hij hik hjk
  have Q := hz i j k hij hik hjk
  unfold deficit at *
  have he := endpoints hb hz hij hik hjk (by linarith) (by linarith)
  rcases lower.eq_or_lt with e|h
  · have H := outside Q.turn P.turn (by linarith) (by linarith)
    rw [min_eq_right (by linarith)]
    linarith
  have H := outside P.turn.turn Q.turn.turn (by linarith) (by linarith)
  rcases le_total (b i-w i j k i) (b j-w i j k j) with L|L
  · rw [max_eq_right L] at he
    rw [min_eq_right (by linarith)]
    linarith
  rw [max_eq_left L] at he
  rw [min_eq_left (by linarith)]
  linarith

open Finset

variable [Fintype I]

/-- Same total and same index of a maximum force equal feasible
vectors once an outside label and the common shift are known. -/
theorem one_per_index {a : I → ℝ} {c : ℝ}
    (ha : Feasible w a) (hb : Feasible w b) (hz : Feasible w z)
    {i j : I} (hij : i ≠ j)
    (h₁ : 0 < deficit z c a i) (h₂ : 0 < deficit z c b i)
    (za : deficit z c a j = 0) (zb : deficit z c b j = 0)
    (la : ∀ k, 0 ≤ deficit z c a k ∧ deficit z c a k ≤ deficit z c a i)
    (lb : ∀ k, 0 ≤ deficit z c b k ∧ deficit z c b k ≤ deficit z c b i)
    (he : ∑ k, deficit z c a k = ∑ k, deficit z c b k) : a = b := by
  have mono (k : I) :
      (deficit z c a i ≤ deficit z c b i → deficit z c a k ≤ deficit z c b k) ∧
      (deficit z c b i ≤ deficit z c a i → deficit z c b k ≤ deficit z c a k) := by
    by_cases hik : i = k
    · subst k
      simp
    by_cases hjk : j = k
    · subst k
      rw [za,zb]
      simp
    rw [truncate ha hz hij hik hjk h₁ za (la k).1 (la k).2,
      truncate hb hz hij hik hjk h₂ zb (lb k).1 (lb k).2]
    exact ⟨fun h ↦ min_le_min h le_rfl,fun h ↦ min_le_min h le_rfl⟩
  funext k
  rcases le_total (deficit z c a i) (deficit z c b i) with h|h
  · have hsum : ∑ t, (deficit z c b t-deficit z c a t) = 0 := by
      rw [sum_sub_distrib,he,sub_self]
    have ht := (sum_eq_zero_iff_of_nonneg
      (fun t _ ↦ sub_nonneg.mpr ((mono t).1 h))).mp hsum k (mem_univ k)
    unfold deficit at ht
    linarith
  have hsum : ∑ t, (deficit z c a t-deficit z c b t) = 0 := by
    rw [sum_sub_distrib,he,sub_self]
  have ht := (sum_eq_zero_iff_of_nonneg
    (fun t _ ↦ sub_nonneg.mpr ((mono t).2 h))).mp hsum k (mem_univ k)
  unfold deficit at ht
  linarith

/-- If positive differences precede negative differences in a
linear order, all prefix sums are nonnegative. A prefix is a lower set. -/
theorem prefix_nonnegative {p : Finset I} {d : I → ℝ} (h : ∑ i, d i = 0)
    (g : ∀ i ∈ p, ∀ j ∉ p, d i < 0 → 0 < d j → False) :
    0 ≤ ∑ i ∈ p, d i := by
  classical
  by_cases k : ∀ i ∈ p, 0 ≤ d i
  · exact sum_nonneg k
  push Not at k
  obtain ⟨i,hi,hn⟩ := k
  have hh : ∑ j ∈ pᶜ, d j ≤ 0 := sum_nonpos fun j hj ↦
    le_of_not_gt (g i hi j (mem_compl.mp hj) hn)
  have he := sum_add_sum_compl p d
  linarith

end DegreeInvariants.Conductor.Splits
