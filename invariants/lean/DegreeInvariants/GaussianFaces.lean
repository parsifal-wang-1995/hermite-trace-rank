module

public import DegreeInvariants.ScaleScore

/-!
# The three types of initial equations of a covariance pencil

The coefficients are real. Initial forms are evaluated as complex
rational functions with exceptional arguments 0 and -1.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Finset

variable {n m j i : ℕ} {c : ℕ → ℝ} {x : ℂ}

private theorem short_sum (f : ℕ → ℂ) (hj : j < n) (hz : ∀ i, j < i → f i = 0) :
    ∑ i ∈ range n, f i = ∑ i ∈ range j, f i + f j := by
  rw [← sum_range_add_sum_Ico f hj, sum_range_succ]
  rw [sum_eq_zero (s := Ico (j+1) n) (fun i hi ↦ hz i (mem_Ico.mp hi).1), add_zero]

theorem u_even (x : ℂ) (j i : ℕ) :
    u (2*j) 0 x i = if i < j then 1/x else if i = j then 1/(x+1) else 0 := by
  rw [u,den_zero,zero_pow_eq]
  unfold sizeAt
  split_ifs <;> first | solve | omega | simp

theorem u_odd (x : ℂ) (j i : ℕ) :
    u (2*j+1) 0 x i = if i ≤ j then 1/x else 0 := by
  rw [u,den_zero,zero_pow_eq]
  unfold sizeAt
  split_ifs <;> first | solve | omega | simp

theorem w_inner (c : ℕ → ℝ) (x : ℂ) (hj : j ≤ m) (i : ℕ) :
    w m (2*j) c 0 x i = if i < j then c i / x else if i = j then c j / (x+1) else 0 := by
  rw [w,den_zero,zero_pow_eq]
  unfold wOrder sizeAt shift
  split_ifs <;> first | solve | omega | simp_all

theorem w_outer (c : ℕ → ℝ) (x : ℂ) (hj : m < j) (i : ℕ) :
    w m (2*j) c 0 x i = if i = j then c j / (x+1) else 0 := by
  rw [w,den_zero,zero_pow_eq]
  unfold wOrder sizeAt shift
  split_ifs <;> first | solve | omega | simp_all

def mass (c : ℕ → ℝ) (m j i : ℕ) : ℝ :=
  if max i m = j then c i else 0

def leftMass (c : ℕ → ℝ) (m j : ℕ) : ℝ := ∑ i ∈ range (j+1), mass c m j i

theorem w_gap (c : ℕ → ℝ) (x : ℂ) (hj : m ≤ j) (i : ℕ) :
    w m (2*j+1) c 0 x i = if i ≤ j then mass c m j i / x
        else if i = j+1 then (c (j+1) : ℂ) else 0 := by
  rw [w,den_zero,zero_pow_eq]
  unfold wOrder sizeAt shift mass
  split_ifs <;> first | solve | omega | simp_all

theorem sum_u_even (x : ℂ) (hj : j < n) :
    ∑ i ∈ range n, u (2*j) 0 x i = j / x + 1/(x+1) := by
  simp_rw [u_even]
  rw [short_sum _ hj (fun i hi ↦ by simp [hi.ne', hi.not_gt])]
  have he (i : ℕ) (hi : i ∈ range j) :
      (if i < j then 1/x else if i = j then 1/(x+1) else 0) = 1/x :=
    ite_eq_left (mem_range.mp hi)
  rw [sum_congr rfl he]
  simp [div_eq_mul_inv]

def total (c : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, c i

def quadratic (n p : ℕ) (δ : ℝ) (x : ℂ) : ℂ :=
  ((n : ℂ)-p) * (x+1)^2 + (n-1)*(δ : ℂ)*x^2 - (1+p*(δ : ℂ))*x*(x+1)

theorem inner_formula (hj : j ≤ m) (hn : j < n) {δ : ℝ} (hc : c j = total c j * δ)
    (hx : x ≠ 0) (hy : x+1 ≠ 0) :
    initial n m (2*j) c x =
      (total c j : ℂ) * quadratic n j δ x / (x^2 * (x+1)^2) := by
  let U := u (2*j) 0 x
  let W := w m (2*j) c 0 x
  have hw (i : ℕ) (hi : j < i) : W i = 0 := by
    simp [W,w_inner c x hj,hi.not_gt,hi.ne']
  have he (i : ℕ) (hi : i ∈ range j) : W i = c i / x := by
    simp [W,w_inner c x hj,mem_range.mp hi]
  have hsum : ∑ i ∈ range j, W i = (total c j : ℂ) / x := by
    rw [sum_congr rfl he, total, Complex.ofReal_sum,sum_div]
  have hsum' : ∑ i ∈ range j, W i * U i = (total c j : ℂ) / x * (1/x) := by
    rw [← hsum,sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    simp [U,u_even,mem_range.mp hi]
  have hu : U j = 1/(x+1) := by simp [U,u_even]
  have hjw : W j = c j / (x+1) := by simp [W,w_inner c x hj]
  change core n U W = _
  unfold core
  rw [sum_u_even x hn,short_sum _ hn hw,
    short_sum _ hn (fun i hi ↦ by rw [hw i hi,zero_mul]),hsum,hsum',hu,hjw,hc]
  rw [Complex.ofReal_mul]
  unfold quadratic
  field_simp
  ring

theorem outer_formula (hj : m < j) (hn : j < n)
    (hx : x ≠ 0) (hy : x+1 ≠ 0) :
    initial n m (2*j) c x = (c j : ℂ) * (((n:ℂ)-j-1)*x-j) / (x * (x+1)^2) := by
  unfold initial core
  rw [sum_u_even x hn]
  simp_rw [w_outer c x hj, ite_mul, zero_mul, sum_ite_eq', ite_eq_left (mem_range.mpr hn)]
  rw [u_even]
  simp only [lt_self_iff_false, ite_false, ite_true]
  field_simp
  ring

theorem gap_formula (hj : m ≤ j) (hn : j+1 < n) (hx : x ≠ 0) :
    initial n m (2*j+1) c x =
    (((n:ℂ)-j-1) * leftMass c m j - (j+1)*(c (j+1) : ℂ)*x) / x^2 := by
  let U := u (2*j+1) 0 x
  let W := w m (2*j+1) c 0 x
  have hu (i : ℕ) (hi : j < i) : U i = 0 := by simp [U,u_odd,hi.not_ge]
  have hw (i : ℕ) (hi : j+1 < i) : W i = 0 := by
    simp [W,w_gap c x hj, (show j < i by omega).not_ge,hi.ne']
  have he (i : ℕ) (hi : i ∈ range (j+1)) : W i = mass c m j i / x := by
    simp [W,w_gap c x hj,Nat.le_of_lt_succ (mem_range.mp hi)]
  have he' (i : ℕ) (hi : i ∈ range (j+1)) : U i = 1/x := by
    simp [U,u_odd,Nat.le_of_lt_succ (mem_range.mp hi)]
  have hsum : ∑ i ∈ range (j+1), W i = (leftMass c m j : ℂ) / x := by
    rw [sum_congr rfl he, leftMass, Complex.ofReal_sum,sum_div]
  have hsum' : ∑ i ∈ range (j+1), W i * U i = (leftMass c m j : ℂ) / x * (1/x) := by
    rw [← hsum,sum_mul]
    exact sum_congr rfl fun i hi ↦ by rw [he' i hi]
  have hsum'' : ∑ i ∈ range (j+1), U i = (j+1 : ℂ)/x := by
    rw [sum_congr rfl he']
    simp [div_eq_mul_inv]
  have hjw : W (j+1) = c (j+1) := by simp [W,w_gap c x hj]
  change core n U W = _
  unfold core
  rw [short_sum W hn hw,short_sum U hn (fun i hi ↦ hu _ (by omega)),
    short_sum _ hn (fun i hi ↦ by rw [hw i hi,zero_mul]),hu _ (Nat.lt_succ_self j),
    hjw,hsum,hsum',hsum'']
  field_simp
  ring

end DegreeInvariants.Covariance
