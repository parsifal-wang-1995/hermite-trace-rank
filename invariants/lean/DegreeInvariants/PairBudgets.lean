module

public import DegreeInvariants.CopyWindows

/-!
# The last unknown quota for two sheets on each side

At relative price s ≥ 1 the second discounted Smith term is
max(a*s,w). Moving one quota changes just this term and the next.
A strict gain at the minimizer suffices, even if minimizers differ.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.PairBudget

theorem gain {u v k : ℝ} (hu : 0 < u) (hv : u ≤ v) (hk : k ≤ u^2) :
    u + k/u ≤ v + k/v ∧ (u < v → u + k/u < v + k/v) := by
  have hp := hu.trans_le hv
  have h0 : u^2 ≤ u*v := by rw [sq]; exact mul_le_mul_of_nonneg_left hv hu.le
  have eq : v + k/v - (u + k/u) = (v-u)*(u*v-k)/(u*v) := by
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    rw [eq]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hv)
      (sub_nonneg.mpr (hk.trans h0))) (mul_pos hu hp).le
  intro h
  have ht : k < u*v := by
    apply lt_of_le_of_lt hk
    rw [sq]
    exact mul_lt_mul_of_pos_left h hu
  apply sub_pos.mp
  rw [eq]
  exact div_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)) (mul_pos hu hp)

theorem second_term {a w s b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hu : a ≤ w)
    (hs : 1 ≤ s)
    (h : w < a*s → s^2*(1+a) = b ∧ b ≤ 2*(a*s)) :
    a*s ≤ w := by
  by_contra! hlt
  have hp : 0 < s := by linarith
  have hs' : 1 < s := by
    by_contra! hn
    nlinarith
  obtain ⟨h₁,h₂⟩ := h hlt
  nlinarith [mul_pos (sub_pos.mpr hs') (show 0 < s*(1+a) by positivity),
      mul_le_mul_of_nonneg_left ha' hp.le]

theorem strict {u v k S T : ℝ} (hu : 0 < u) (hv : u < v) (hk : k ≤ u^2)
    (A B f : ℝ) (hA : A = (f+(u+k/u))*S) (hB : B = (f+(v+k/v))*S)
    (hS : 0 < S) (hT : T ≤ A) : T < B := by
  apply lt_of_le_of_lt hT
  rw [hA,hB]
  have := (gain hu hv.le hk).2 hv
  exact mul_lt_mul_of_pos_right (by linarith) hS

/-- For a fixed u=1/Q, the window for N ends no later than the
window for N+t begins, whenever the size increment t is at least 8. -/
theorem separate {u A B : ℝ} (hu : 1 ≤ u) (ha : 0 < A)
    {N t : ℕ} (ht : 8 ≤ t) (hb : A ≤ B*u^t) :
    A*u^(2*N+3) ≤ B*u^(2*(N+t)-5) := by
  have hpos : 0 < u := by linarith
  have hB : 0 < B := pos_of_mul_pos_left (ha.trans_le hb) (pow_pos hpos t).le
  calc
    _ ≤ (B*u^t)*u^(2*N+3) :=
      mul_le_mul_of_nonneg_right hb (pow_pos hpos _).le
    _ = B*u^(t+(2*N+3)) := by rw [mul_assoc,← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) hB.le

/-- The window bound already forces a strictly nonuniform count ratio. -/
theorem required {u A r : ℝ} (hu : 1 < u) {N : ℕ} (hn : 6 ≤ N)
    (ha : 1 ≤ A*u^N) (hr : A*u^(2*N-5) < r) :
    1 < u^(N-5) ∧ u^(N-5) < r := by
  have hpos : 0 < u := by linarith
  constructor
  · apply lt_of_lt_of_le hu
    have h := pow_le_pow_right₀ hu.le (show 1 ≤ N-5 by omega)
    rwa [pow_one] at h
  apply lt_of_le_of_lt _ hr
  rw [show 2*N-5 = N+(N-5) by omega,pow_add,← mul_assoc]
  exact le_mul_of_one_le_left (pow_pos hpos _).le ha

end DegreeInvariants.PairBudget
