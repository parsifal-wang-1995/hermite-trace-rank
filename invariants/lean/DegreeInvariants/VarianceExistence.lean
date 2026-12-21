module

public import DegreeInvariants.VarianceHessian

/-!
# A global minimum on the positive variance hyperplane

The three free coordinates are positive. Their sum is the fourth
variance. Compactness is obtained from explicit scalar sublevel bounds.
The fourth sample entry is allowed to vary.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Variance
open DegreeInvariants.Eliminant Finset Real

def phi (s y : ℝ) := log y + s*y⁻¹

def loss (T : ℝ) (x : Direction) :=
  phi 1 (x 0) + phi 1 (x 1) + phi 1 (x 2) + phi T (total x)

def Best (T : ℝ) (x : Direction) : Prop :=
  positive x ∧ ∀ z, positive z → loss T x ≤ loss T z

theorem feasible_iff {x : Direction} : positive x ↔ ∀ i, 0 < x i := by
  constructor
  · intro h i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
  intro h i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  exact add_pos (add_pos (h 0) (h 1)) (h 2)

variable {T y c : ℝ} {x : Direction}

private theorem lower (h : 0 < y) : 1 ≤ phi 1 y := by
  have he := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at he
  rw [phi,one_mul]
  linarith

private theorem above_zero (ht : 1 ≤ T) (hy : 0 < y) : 1 ≤ phi T y := by
  refine (lower hy).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (inv_pos.mpr hy).le)

private theorem inside {y c : ℝ} (h : 0 < y) (hc : 0 < c) (hle : phi 1 y ≤ c) :
    1/(2*c) ≤ y ∧ y ≤ exp c := by
  have hlo := lower (mul_pos (by norm_num : (0:ℝ)<2) h)
  rw [phi,log_mul (by norm_num) h.ne',one_mul,mul_inv_rev] at hlo
  have htwo := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [phi,one_mul] at hle
  have hh : y⁻¹ ≤ 2*c := by linarith
  refine ⟨?_, (log_le_iff_le_exp h).mp (by linarith [inv_pos.mpr h])⟩
  rw [one_div,inv_le_iff_one_le_mul₀ (by positivity : 0 < 2*c)]
  have h' := mul_le_mul_of_nonneg_right hh h.le
  rwa [inv_mul_cancel₀ h.ne',mul_comm (2*c)] at h'

private def region (c : ℝ) : Set Direction :=
  Set.Icc (fun _ ↦ 1/(2*c)) (fun _ ↦ exp c)

private theorem within (hc : 0 < c) (hx : positive x) (ht : 1 ≤ T) (h : loss T x ≤ c) :
    x ∈ region c := by
  have hp := feasible_iff.mp hx
  have h₀ := lower (hp 0)
  have h₁ := lower (hp 1)
  have h₂ := lower (hp 2)
  have h₃ := above_zero ht (show 0 < total x from hx 3)
  have hl (i) : phi 1 (x i) ≤ c := by
    unfold loss at h
    fin_cases i <;> simp <;> linarith
  exact ⟨fun i ↦ (inside (hp i) hc (hl i)).1,fun i ↦ (inside (hp i) hc (hl i)).2⟩

private theorem feasible (hc : 0 < c) (hx : x ∈ region c) : positive x :=
  feasible_iff.mpr fun i ↦ lt_of_lt_of_le (by change (0:ℝ) < 1/(2*c); positivity) (hx.1 i)

private theorem continuous_region (hc : 0 < c) (T : ℝ) :
    ContinuousOn (loss T) (region c) := by
  have hh {f : Direction → ℝ} (h : Continuous f) (hp : ∀ x ∈ region c, 0 < f x) (s : ℝ) :
      ContinuousOn (fun x ↦ phi s (f x)) (region c) := by
    have ne : ∀ x ∈ region c, f x ≠ 0 := fun x hx ↦ (hp x hx).ne'
    exact (h.continuousOn.log ne).add (continuousOn_const.mul (h.continuousOn.inv₀ ne))
  have hp (j : Fin 3) := hh (continuous_apply j) (fun x hx ↦
    feasible_iff.mp (feasible hc hx) j) 1
  have hs : Continuous (total (K := ℝ)) :=
    ((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)
  exact (((hp 0).add (hp 1)).add (hp 2)).add
    (hh hs (fun _ hx ↦ feasible hc hx 3) T)

theorem exists_best (ht : 1 ≤ T) : ∃ x, Best T x := by
  let v : Direction := fun _ ↦ 1
  have hp : positive v := feasible_iff.mpr fun _ ↦ by simp [v]
  let c := loss T v
  have hc : 0 < c := by
    have h := above_zero ht (show 0 < total v from hp 3)
    unfold c loss
    have : 1 ≤ phi 1 (v 0) := lower (by simp [v])
    change 0 < phi 1 (v 0) + phi 1 (v 0) + phi 1 (v 0) + phi T (total v)
    linarith
  have hvc : v ∈ region c := within hc hp ht le_rfl
  have compact : IsCompact (region c) := isCompact_Icc
  obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn ⟨_,hvc⟩ (continuous_region hc T)
  refine ⟨x,feasible hc hx,fun y hy ↦ ?_⟩
  rcases le_total (loss T y) c with h|h
  · exact hmin (within hc hy ht h)
  exact (hmin hvc).trans h

end DegreeInvariants.Variance
