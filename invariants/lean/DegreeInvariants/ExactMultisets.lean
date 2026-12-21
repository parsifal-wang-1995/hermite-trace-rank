module

public import DegreeInvariants.Midpoint

/-! # From an integral independence test to recovery of multisets -/

@[expose] public section
noncomputable section
namespace DegreeInvariants

theorem exact_multisets {α : Type} (f : α → ℝ) {A B : Multiset α} {P : α → Prop}
    (hA : ∀ b ∈ A, P b) (hB : ∀ b ∈ B, P b)
    (nz : ∀ (T : Finset α), T.Nonempty → (∀ b ∈ T, P b) →
      ∀ c : α → ℤ, (∀ b ∈ T, c b ≠ 0) → ∑ b ∈ T, (c b : ℝ) * f b ≠ 0)
    (h : (A.map f).sum = (B.map f).sum) : A = B := by
  classical
  let S := A.toFinset ∪ B.toFinset
  let c (b : α) : ℤ := A.count b - (B.count b : ℤ)
  have count (L : Multiset α) (hL : L.toFinset ⊆ S) :
      (L.map f).sum = ∑ b ∈ S, (L.count b : ℝ) * f b := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset hL ?_
    intro b _ hb
    rw [Multiset.count_eq_zero.mpr (by simpa using hb), Nat.cast_zero, zero_mul]
  have sum0 : (∑ b ∈ S, (c b : ℝ) * f b) = 0 := by
    simp only [c, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    rw [← count A Finset.subset_union_left, ← count B Finset.subset_union_right]
    exact sub_eq_zero.mpr h
  apply Multiset.ext.mpr
  intro b
  by_contra ne
  have hb : b ∈ S := by
    by_contra nh
    simp only [S, Finset.mem_union, Multiset.mem_toFinset, not_or] at nh
    exact ne ((Multiset.count_eq_zero.mpr nh.1).trans (Multiset.count_eq_zero.mpr nh.2).symm)
  let T := S.filter fun i => c i ≠ 0
  have hT : T.Nonempty := ⟨b, Finset.mem_filter.mpr
    ⟨hb,sub_ne_zero.mpr (by exact_mod_cast ne)⟩⟩
  have ht (i : α) (hi : i ∈ T) : P i := by
    have hS := (Finset.mem_filter.mp hi).1
    simp only [S, Finset.mem_union, Multiset.mem_toFinset] at hS
    exact hS.elim (hA i) (hB i)
  apply nz T hT ht c (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [Finset.sum_subset (show T ⊆ S from Finset.filter_subset _ _) _]
  · exact sum0
  · intro j hj hnj
    have hz : c j = 0 := by
      by_contra nz
      exact hnj (Finset.mem_filter.mpr ⟨hj,nz⟩)
    rw [hz,Int.cast_zero,zero_mul]

theorem scale_transcendental : Transcendental ℤ ((Real.exp (-2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  apply Complex.transcendental_exp
  · norm_num
  · push_cast
    exact_mod_cast (isAlgebraic_intCast (R := ℤ) (A := ℂ) (-2))

theorem scale_transcendental_rat : Transcendental ℚ ((Real.exp (-2) : ℝ) : ℂ) :=
  fun alg => scale_transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr alg)

end DegreeInvariants
