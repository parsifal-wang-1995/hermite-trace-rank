module

public import DegreeInvariants.BranchPrices
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# An integer obstruction to small numbers of copies

u is the inverse of the discount. A marginal price computation places two
count ratios in a short interval above one and far above one respectively.
The last step uses only integrality. The obstruction holds at *each* u.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.CopyBound

variable {u : ℝ}

theorem growth (hu : 1 ≤ u) (n : ℕ) :
    (n:ℝ) * (u-1) + 1 ≤ u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ u by linarith),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (u-1))]

theorem distant (hu : 1 ≤ u) {a b c j k t : ℕ} (ha : 0 < a)
    (h₁ : a < b) (h₂ : (b:ℝ) < a*u^j) (h₃ : (a:ℝ)*u^k < c)
    (ht : j*t ≤ k) : t < c := by
  have ea : (0:ℝ) < a := by exact_mod_cast ha
  have hgap : (a:ℝ)+1 ≤ b := by exact_mod_cast h₁
  have h4 : (1:ℝ) ≤ a*(u^j-1) := by linarith
  have h5 := growth (one_le_pow₀ hu (n := j)) t
  rw [← pow_mul] at h5
  have h6 := mul_le_mul_of_nonneg_left
    (h5.trans (pow_le_pow_right₀ hu ht)) ea.le
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have : (t:ℝ) < c := by
    nlinarith only [h₃, ea, h6, mul_le_mul_of_nonneg_left h4 ht0]
  exact_mod_cast this

/-- Propagate the two slope bounds and the price window into count bounds. -/
theorem compare {m b s : ℝ} {h k t : ℕ} (hu : 1 < u)
    (hc : m = b * s^2) (hlo : 1 ≤ b * u^h)
    (hw : u^k < s) (hexp : h+t ≤ 2*k) : u^t < m := by
  have up : 0 < u := by linarith
  have pos : 0 < b := pos_of_mul_pos_left (by linarith : 0 < b * u^h) (pow_pos up _).le
  have h1 : u^t ≤ b * u^(h+t) := by
    rw [pow_add, ← mul_assoc]
    exact le_mul_of_one_le_left (pow_pos up _).le hlo
  rw [hc]
  apply lt_of_le_of_lt h1
  apply mul_lt_mul_of_pos_left _ pos
  apply lt_of_le_of_lt (pow_le_pow_right₀ hu.le hexp)
  rw [mul_comm, pow_mul]
  nlinarith [pow_pos up k]

theorem compare_upper {m b s : ℝ} {h k t : ℕ} (hu : 1 < u)
    (hc : m = b * s^2) (hhi : b * u^h ≤ 1)
    (hs : 0 < s) (hw : s < u^k) (hexp : 2*k ≤ h+t) : m < u^t := by
  have up : 0 < u := by linarith
  have h1 : s^2 < u^(h+t) := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ hu.le hexp)
    rw [mul_comm, pow_mul]
    nlinarith
  rw [hc]
  apply lt_of_mul_lt_mul_right _ (pow_pos up h).le
  calc
    _ = (b * u^h) * s^2 := by ring
    _ ≤ s^2 := mul_le_of_le_one_left (sq_nonneg _) hhi
    _ < u^t * u^h := by simpa only [pow_add,mul_comm (u^h)] using h1

/-- Three branches of common index e.  On the open signal region, s and
v are the price ratios and b and d are the ratios of active slopes. -/
theorem three (hu : 1 < u) {a c g N e : ℕ} {s v b d : ℝ}
    (ha : 0 < a) (he : 3 ≤ e)
    (sc : (c:ℝ)/a = b*s^2) (vc : (g:ℝ)/a = d*v^2)
    (bl : 1 ≤ b*u^(3*e)) (bh : b*u^e ≤ 1)
    (dl : 1 ≤ d*u^(e*(N+5)))
    (sl : u^(2*e-1) < s) (sh : s < u^(2*e+1)) (vl : u^(e*(N+4)-1) < v) :
    (e*(N+3)-2)/(3*e+2) < g := by
  have up : 0 < u := by linarith
  have hp : 0 < s := (pow_pos up _).trans sl
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hg := compare (t := e*(N+3)-2) hu vc dl vl
    (by simp only [Nat.mul_add]; omega)
  have h1 := compare (t := 0) hu sc bl sl (by omega)
  rw [pow_zero, lt_div_iff₀ ha', one_mul] at h1
  have h2 := compare_upper (t := 3*e+2) hu sc bh hp sh (by omega)
  rw [div_lt_iff₀ ha', mul_comm] at h2
  rw [lt_div_iff₀ ha', mul_comm] at hg
  exact distant hu.le ha (by exact_mod_cast h1) h2 hg (Nat.mul_div_le _ _)

/-- A common bound for two inputs tested at one fixed discount.
The small example forces the discount near one, the large one forces
its k-th inverse power below the common budget. -/
theorem two (hu : 1 ≤ u) {a b g K k t : ℕ} (hab : a < b)
    (hsmall : (b:ℝ) ≤ a*u^g) (hbudget : a ≤ K)
    (hlarge : u^k < K) (ht : g*K*t ≤ k) :
    2^t < K := by
  have h0 := one_le_pow₀ hu (n := g)
  have ha' : (a:ℝ) ≤ K := by exact_mod_cast hbudget
  have hg : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hc : 1 ≤ (K:ℝ)*(u^g-1) := by
    nlinarith [mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr h0)]
  have x := growth h0 K
  rw [← pow_mul] at x
  have big : (2:ℝ) ≤ u^(g*K) := by linarith
  have z := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) big t
  rw [← pow_mul] at z
  have h := (z.trans (pow_le_pow_right₀ hu ht)).trans_lt hlarge
  exact_mod_cast h

end DegreeInvariants.CopyBound
