module

public import DegreeInvariants.GaussianScore

/-!
# A common scaling for each Newton face of the score equation

Indices start at zero, and t = b⁻² tends to zero through positive reals.
The cluster is 0 through m. At scale k evaluate the polynomial at x/t^k.
All expressions used in the limit have only nonnegative powers of t.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Polynomial Finset Filter Topology

def poles (t : ℝ) (i : ℕ) : ℝ := (t^(2*i))⁻¹
def sample (m : ℕ) (c : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ := c i / t^(max i m)
def pencil (n m : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℂ[X] := score n (poles t) (sample m c t)

def shift (m k : ℕ) := min k (m+(k+1)/2)
def sizeAt (k i : ℕ) := max k (2*i)
def wOrder (m k i : ℕ) := sizeAt k i + m - (max i m + shift m k)
def den (k : ℕ) (t x : ℂ) (i : ℕ) :=
  t^(sizeAt k i - k) * x + t^(sizeAt k i - 2*i)

def u (k : ℕ) (t x : ℂ) (i : ℕ) := t^(sizeAt k i - k) / den k t x i
def w (m k : ℕ) (c : ℕ → ℝ) (t x : ℂ) (i : ℕ) :=
  (c i : ℂ) * t^(wOrder m k i) / den k t x i

def core (n : ℕ) (U W : ℕ → ℂ) : ℂ :=
  n * (∑ i ∈ range n, W i * U i) - (∑ i ∈ range n, W i) * (∑ i ∈ range n, U i)

def factor (n m k : ℕ) (t : ℝ) : ℂ :=
  (∏ i ∈ range n, ((t : ℂ)^sizeAt k i)^2) *
    ((t : ℂ)^m / ((t : ℂ)^shift m k * (t : ℂ)^k))

def initial (n m k : ℕ) (c : ℕ → ℝ) (x : ℂ) : ℂ :=
  core n (u k 0 x) (w m k c 0 x)

variable {n m k i : ℕ} {t : ℝ} {x y : ℂ} {c : ℕ → ℝ}

theorem den_eq (k i : ℕ) (x : ℂ) (ht : t ≠ 0) :
    den k t x i = (t : ℂ)^sizeAt k i * (x / t^k + poles t i) := by
  have h := Complex.ofReal_ne_zero.mpr ht
  simp only [den, poles, sizeAt, Complex.ofReal_inv, Complex.ofReal_pow,
    pow_sub₀ _ h (le_max_left _ _), pow_sub₀ _ h (le_max_right _ _),div_eq_mul_inv]
  ring

theorem u_eq (k i : ℕ) (x : ℂ) (ht : t ≠ 0) :
    u k t x i = (t : ℂ)⁻¹^k * (1 / (x / t^k + (poles t i : ℂ))) := by
  have h := Complex.ofReal_ne_zero.mpr ht
  rw [u,den_eq _ _ _ ht,pow_sub₀ _ h (show k ≤ sizeAt k i from le_max_left _ _),
    inv_pow,mul_div_mul_left _ _ (pow_ne_zero _ h)]
  ring

theorem w_eq (m k i : ℕ) (c : ℕ → ℝ) (x : ℂ) (ht : t ≠ 0) :
    w m k c t x i = (t : ℂ)^m / (t : ℂ)^shift m k *
      ((sample m c t i : ℂ) / (x / t^k + (poles t i : ℂ))) := by
  have h := Complex.ofReal_ne_zero.mpr ht
  have he : max i m + shift m k ≤ sizeAt k i + m := by
    unfold shift sizeAt
    omega
  rw [w,wOrder,den_eq _ _ _ ht,pow_sub₀ _ h he,pow_add,pow_add]
  simp only [sample,Complex.ofReal_div,Complex.ofReal_pow]
  rw [show (c i : ℂ) * ((t^sizeAt k i * (t : ℂ)^m) *
    ((t : ℂ)^max i m * (t : ℂ)^shift m k)⁻¹) =
    (t : ℂ)^sizeAt k i * ((c i : ℂ) * (t : ℂ)^m *
    ((t : ℂ)^max i m * (t : ℂ)^shift m k)⁻¹) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ h)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem core_scale (s a : ℕ → ℝ) (n : ℕ) (z A B : ℂ) :
    core n (fun i ↦ A * (1 / (z + a i))) (fun i ↦ B * ((s i : ℂ) / (z + a i))) =
      B * A * funScore n a s z := by
  unfold core funScore
  have h (i : ℕ) :
      B * ((s i : ℂ) / (z + a i)) * (A * (1 / (z + a i))) =
      B * A * ((s i : ℂ) / (z + a i)^2) := by
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  simp_rw [h,← mul_sum]
  ring

theorem pencil_scaled (c : ℕ → ℝ) (ht : t ≠ 0)
    (hr : Regular n (poles t) (x / t^k)) :
    factor n m k t * (pencil n m c t).eval (x / t^k) =
      (∏ i ∈ range n, den k t x i ^ 2) *
        core n (u k t x) (w m k c t x) := by
  rw [pencil,score_eval _ hr]
  have hu := funext fun i ↦ u_eq k i x ht
  have hw := funext fun i ↦ w_eq m k i c x ht
  change u k t x = _ at hu
  change w m k c t x = _ at hw
  rw [hu,hw,core_scale,inv_pow]
  simp_rw [fun i ↦ den_eq k i x ht,mul_pow,prod_mul_distrib]
  simp only [factor,div_eq_mul_inv,mul_inv_rev]
  ring

theorem den_zero (k i : ℕ) (x : ℂ) :
    den k 0 x i = if 2*i < k then x else if 2*i = k then x+1 else 1 := by
  unfold den sizeAt
  split_ifs <;> simp only [zero_pow_eq] <;> split_ifs <;>
    first | solve | omega | simp

theorem den_ne (k i : ℕ) (hx : x ≠ 0) (hy : x+1 ≠ 0) : den k 0 x i ≠ 0 := by
  rw [den_zero]
  split_ifs <;> simp_all

theorem den_limit (k i : ℕ) (x : ℂ) :
    Tendsto (fun t : ℝ ↦ den k t x i) (𝓝[>] 0) (𝓝 (den k 0 x i)) :=
  ((scale_tends.pow _).mul_const x).add (scale_tends.pow _)

theorem pencil_limit (n m k : ℕ) (c : ℕ → ℝ) (hx : x ≠ 0) (hy : x+1 ≠ 0) :
    Tendsto (fun t : ℝ ↦ factor n m k t * (pencil n m c t).eval (x / t^k))
      (𝓝[>] 0) (𝓝 ((∏ i ∈ range n, den k 0 x i ^ 2) * initial n m k c x)) := by
  have hu (i : ℕ) : Tendsto (fun t : ℝ ↦ u k t x i) (𝓝[>] 0) (𝓝 (u k 0 x i)) :=
    (scale_tends.pow _).div (den_limit _ _ _) (den_ne _ _ hx hy)
  have hw (i : ℕ) : Tendsto (fun t : ℝ ↦ w m k c t x i) (𝓝[>] 0) (𝓝 (w m k c 0 x i)) :=
    ((scale_tends.pow _).const_mul _).div (den_limit _ _ _) (den_ne _ _ hx hy)
  have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), Regular n (poles t) (x / t^k) := by
    apply (eventually_all_finset (range n)).mpr
    intro i _
    filter_upwards [positive_scale,(den_limit k i x).eventually_ne (den_ne k i hx hy)]
      with t ht hd
    rw [den_eq k i x ht.ne'] at hd
    exact right_ne_zero_of_mul hd
  have h : Tendsto (fun t : ℝ ↦ core n (u k t x) (w m k c t x))
      (𝓝[>] 0) (𝓝 (initial n m k c x)) := by
    unfold initial core
    exact ((tendsto_finsetSum _ fun i _ ↦ (hw i).mul (hu i)).const_mul _).sub
      ((tendsto_finsetSum _ fun i _ ↦ hw i).mul (tendsto_finsetSum _ fun i _ ↦ hu i))
  have hD := tendsto_finsetProd (range n) fun i _ ↦ (den_limit k i x).pow 2
  apply (hD.mul h).congr'
  filter_upwards [positive_scale,hr] with t ht hreg
  exact (pencil_scaled c ht.ne' hreg).symm

theorem lift_initial (hx : x ≠ 0) (hy : x+1 ≠ 0) (h : initial n m k c x = 0)
    (h₁ : y ≠ 0) (h₂ : y+1 ≠ 0) (h₃ : initial n m k c y ≠ 0) :
    ∃ z : ℝ → ℂ, Scaled k x z ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ (pencil n m c t).roots := by
  have hlim := pencil_limit n m k c hx hy
  rw [h,mul_zero] at hlim
  exact initial_branch (Eventually.of_forall fun _ ↦ score_degree _ _ _) k x y _ hlim
    (pencil_limit n m k c h₁ h₂)
    (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (den_ne k i h₁ h₂)) h₃)

end DegreeInvariants.Covariance
