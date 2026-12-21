module

public import DegreeInvariants.PositiveProbes
public import Mathlib.Tactic.Ring

/-!
# Ten variances and a change of orientation

The variables u, v, t denote c(1-c), c²(1-c)t and the path parameter.
We prove the positivity and cubic moment identities as polynomials over ℝ.
The final statements classify the four real directions, determinant signs
and relation coefficients of the leading score system.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Jets

def weighted (u v t : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (1/30 + (-12*v + 3*u - 6*t + 1)/18000) * f 0 0 +
  (3/40 + (20*v - 4*u - t)/12000) * f 0 1 +
  (3/40 + (-8*v + u)/6000) * f 0 2 +
  (1/30 + v/3000) * f 0 3 +
  (3/40 + (-v-u + 5*t - 1)/6000) * f 1 0 +
  (9/20 + (2*v + 2*u + t)/6000) * f 1 1 +
  (3/40 + (-v-u)/6000) * f 1 2 +
  (3/40 + (1-4*t)/6000) * f 2 0 +
  (3/40 - t/12000) * f 2 1 +
  (1/30 + (3*t-1)/18000) * f 3 0

def avg (f : ℝ → ℝ → ℝ) : ℝ :=
  (f 0 0 + f 0 1 + f 0 2 + f 0 3 + f 1 0 + f 1 1 + f 1 2 +
    f 2 0 + f 2 1 + f 3 0) / 10

theorem mass (u v t : ℝ) : weighted u v t (fun _ _ ↦ 1) = 1 := by
  unfold weighted
  ring

theorem positive_weights {u v t : ℝ} (hu : -2 ≤ u ∧ u ≤ 2)
    (hv : -4 ≤ v ∧ v ≤ 4) (ht : -1 ≤ t ∧ t ≤ 1) :
    0 < 1/30 + (-12*v + 3*u - 6*t + 1)/18000 ∧
    0 < 3/40 + (20*v - 4*u - t)/12000 ∧
    0 < 3/40 + (-8*v + u)/6000 ∧
    0 < 1/30 + v/3000 ∧
    0 < 3/40 + (-v-u + 5*t - 1)/6000 ∧
    0 < 9/20 + (2*v + 2*u + t)/6000 ∧
    0 < 3/40 + (-v-u)/6000 ∧
    0 < 3/40 + (1-4*t)/6000 ∧
    0 < 3/40 - t/12000 ∧
    0 < 1/30 + (3*t-1)/18000 := by
  rcases hu with ⟨hu,hu'⟩
  rcases hv with ⟨hv,hv'⟩
  rcases ht with ⟨ht,ht'⟩
  repeat' constructor
  all_goals linarith

theorem parameter_bounds {c t : ℝ} (hc : 0 ≤ c ∧ c ≤ 2) (ht : -1 ≤ t ∧ t ≤ 1) :
    (-2 ≤ c*(1-c) ∧ c*(1-c) ≤ 2) ∧
    (-4 ≤ c*(1-c)*c*t ∧ c*(1-c)*c*t ≤ 4) := by
  have hc' : |c| ≤ 2 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
  have hn : |1-c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have h : |c*(1-c)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hc' hn (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨abs_le.mp h, abs_le.mp ?_⟩
  rw [abs_mul, abs_mul]
  have h' := mul_le_mul h hc' (abs_nonneg _) (by norm_num)
  exact (mul_le_mul h' (abs_le.mpr ht) (abs_nonneg _) (by norm_num)).trans (by norm_num)

def moment (x y : ℝ) (k : ℕ) (i j : ℝ) := (i*x+j*y)^k

theorem first (u v t x y : ℝ) :
    weighted u v t (moment x y 1) = x+y ∧ avg (moment x y 1) = x+y := by
  unfold weighted avg moment
  constructor <;> ring

theorem second (u v t x y : ℝ) :
    weighted u v t (moment x y 2) - (x+y)^2/2 - avg (moment x y 2)/2 =
      -(t*x^2/2+v*y^2)/1000 := by
  unfold weighted avg moment
  ring

set_option maxHeartbeats 800000 in
theorem third (u v t x y : ℝ) :
    -weighted u v t (moment x y 3) + (x+y)*weighted u v t (moment x y 2)
      - (x+y)^3/3 + avg (moment x y 3)/3 = (x^3/3+u*x*y^2)/1000 := by
  unfold weighted avg moment
  ring

def critical (c x y : ℝ) :=
  x^2+c*(1-c)*y^2-x = 0 ∧ 2*c*(1-c)*y*(x-c) = 0

def jac (c x y : ℝ) :=
  (2*x-1)*(2*c*(1-c)*(x-c)) - (2*c*(1-c)*y)^2

theorem directions {c : ℝ} (h : c ≠ 0) (h' : 1-c ≠ 0) (x y : ℝ) :
    critical c x y ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨
      (x = c ∧ y = 1) ∨ (x = c ∧ y = -1) := by
  constructor
  · rintro ⟨a,b⟩
    have hu : 2*c*(1-c) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h) h'
    rw [mul_eq_zero, mul_eq_zero, or_iff_right hu, sub_eq_zero] at b
    rcases b with rfl|hxc
    · have hx : x*(x-1) = 0 := by nlinarith
      rw [mul_eq_zero, sub_eq_zero] at hx
      rcases hx with hx|hx
      · exact Or.inl ⟨hx,rfl⟩
      · exact Or.inr (Or.inl ⟨hx,rfl⟩)
    · subst x
      have hy : c*(1-c)*((y-1)*(y+1)) = 0 := by nlinarith
      have ht := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero h h')
      right; right
      rcases mul_eq_zero.mp ht with h0|h0
      · exact Or.inl ⟨rfl,by linarith⟩
      · exact Or.inr ⟨rfl,by linarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      unfold critical <;> constructor <;> ring

theorem circuit (c : ℝ) :
    (-2*(1-c)) + (-2*c) + 1 + 1 = 0 ∧
    (-2*c) + c + c = 0 ∧
    (-2*(1-c))*jac c 0 0 = -4*(c*(1-c))^2 ∧
    (-2*c)*jac c 1 0 = -4*(c*(1-c))^2 ∧
    jac c c 1 = -4*(c*(1-c))^2 ∧
    jac c c (-1) = -4*(c*(1-c))^2 := by
  unfold jac
  repeat' constructor
  all_goals ring

theorem jac_signs {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) :
    0 < jac c 1 0 ∧ jac c c 1 < 0 ∧ jac c c (-1) < 0 ∧
    (0 < jac c 0 0 ↔ c < 1) ∧ (jac c 0 0 < 0 ↔ 1 < c) := by
  have h : 1-c ≠ 0 := sub_ne_zero.mpr hne.symm
  have hu := sq_pos_of_ne_zero (mul_ne_zero hc.ne' h)
  have he : jac c 1 0 = 2*c*(1-c)^2 := by unfold jac; ring
  have hf : jac c 0 0 = 2*c^2*(1-c) := by unfold jac; ring
  obtain ⟨_,_,_,_,h1,h2⟩ := circuit c
  rw [he,hf,h1,h2]
  have hp : 0 < 2*c^2 := mul_pos two_pos (sq_pos_of_ne_zero hc.ne')
  refine ⟨mul_pos (mul_pos two_pos hc) (sq_pos_of_ne_zero h), by linarith,
    by linarith, ?_, ?_⟩
  · simp [hp, sub_pos]
  · simp [mul_neg_iff, hp, not_lt.mpr hp.le, sub_neg]

theorem one_probe (c : ℝ) :
    DegreeInvariants.Orientation.Opposed (-2*(1-c)) 1 ↔ c < 1 := by
  rw [DegreeInvariants.Orientation.probe_iff one_ne_zero]
  constructor <;> intro h <;> linarith

end DegreeInvariants.Jets
