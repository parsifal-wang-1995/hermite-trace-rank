module

public import DegreeInvariants.GaussianScore

/-!
# The original score equations and the directional polynomial

For complex x,y the determinant must be nonzero. The two rational
equations below are exactly the derivatives of the negative log likelihood
(up to an overall sign). The scale is forced and cannot vanish at
a regular direction of the polynomial for positive sample entries.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Polynomial Finset

def sig (a : ℕ → ℝ) (x y : ℂ) (i : ℕ) := x + (a i : ℂ) * y

def grad (a s : ℕ → ℝ) (x y : ℂ) (i : ℕ) :=
  s i / sig a x y i ^ 2 - 1 / sig a x y i

def Critical (n : ℕ) (a s : ℕ → ℝ) (x y : ℂ) : Prop :=
  (∀ i ∈ range n, sig a x y i ≠ 0) ∧
  ∑ i ∈ range n, grad a s x y i = 0 ∧
  ∑ i ∈ range n, (a i : ℂ) * grad a s x y i = 0

def Feasible (n : ℕ) (a : ℕ → ℝ) (x y : ℂ) : Prop :=
  ∀ i ∈ range n, (sig a x y i).im = 0 ∧ 0 < (sig a x y i).re

def T (n : ℕ) (a s : ℕ → ℝ) (z : ℂ) :=
  ∑ i ∈ range n, (s i : ℂ) / (z+a i)

def opt (n : ℕ) (a s : ℕ → ℝ) (z : ℂ) := T n a s z / n

variable {n : ℕ} {a s : ℕ → ℝ} {x y z : ℂ}

theorem sig_at (a : ℕ → ℝ) (z y : ℂ) (i : ℕ) :
    sig a (z*y) y i = (z+a i)*y := by unfold sig; ring

private theorem radial (hr : Regular n a z) (hy : y ≠ 0) (s : ℕ → ℝ) :
    y^2 * (z * (∑ i ∈ range n, grad a s (z*y) y i) +
      ∑ i ∈ range n, (a i : ℂ) * grad a s (z*y) y i) =
    T n a s z - n * y := by
  have hc : (n:ℂ)*y = ∑ _i ∈ range n, y := by simp
  rw [T,hc,← sum_sub_distrib,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [grad,sig_at]
  have he := hr i hi
  field_simp

private theorem direction (a s : ℕ → ℝ) (n : ℕ) (z : ℂ) (hy : y ≠ 0) :
    n * y^2 * (∑ i ∈ range n, grad a s (z*y) y i) =
    funScore n a s z + (T n a s z - n*y) * (∑ i ∈ range n, 1 / (z+(a i:ℂ))) := by
  unfold funScore T
  rw [sub_mul,sub_add_sub_cancel]
  simp_rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [grad,sig_at]
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev,← inv_pow]
  field_simp

theorem critical_chart (hn : 0 < n) (a s : ℕ → ℝ) (z : ℂ) (hy : y ≠ 0) :
    Critical n a s (z*y) y ↔
      Regular n a z ∧ y = opt n a s z ∧ funScore n a s z = 0 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · rintro ⟨hs,hx,hy'⟩
    have hr : Regular n a z := fun i hi ↦
      left_ne_zero_of_mul (by simpa only [sig_at] using hs i hi : (z + a i)*y ≠ 0)
    have rad := radial hr hy s
    rw [hx,hy',mul_zero,add_zero,mul_zero] at rad
    have hf := direction a s n z hy
    rw [hx,mul_zero,← rad,zero_mul,add_zero] at hf
    refine ⟨hr,?_,hf.symm⟩
    rw [opt,eq_div_iff nn,mul_comm]
    exact (sub_eq_zero.mp rad.symm).symm
  rintro ⟨hr,he,hf⟩
  have hty : T n a s z - n*y = 0 := by
    rw [he,opt,mul_div_cancel₀ _ nn,sub_self]
  have hd := direction a s n z hy
  rw [hf,hty,zero_mul,add_zero] at hd
  have hx := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero nn (pow_ne_zero _ hy))
  have rad := radial hr hy s
  rw [hty,hx,mul_zero,zero_add] at rad
  exact ⟨fun i hi ↦ by rw [sig_at]; exact mul_ne_zero (hr i hi) hy,
    hx,(mul_eq_zero.mp rad).resolve_left (pow_ne_zero _ hy)⟩

theorem direction_of_root (s : ℕ → ℝ) (hr : Regular n a z) :
    z ∈ (score n a s).roots → funScore n a s z = 0 := by
  intro h
  have he := isRoot_of_mem_roots h
  rw [IsRoot.def,score_eval _ hr] at he
  exact (mul_eq_zero.mp he).resolve_left
    (prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ (hr i hi))

theorem as_real (hz : z.im = 0) : z = (z.re : ℂ) := by
  exact Complex.ext (by simp) (by simp [hz])

theorem T_real (a s : ℕ → ℝ) (n : ℕ) (hz : z.im = 0) :
    T n a s z = ((∑ i ∈ range n, s i / (z.re+a i) : ℝ) : ℂ) := by
  unfold T
  conv_lhs => rw [as_real hz]
  push_cast
  rfl

theorem opt_real (a s : ℕ → ℝ) (n : ℕ) (hz : z.im = 0) :
    opt n a s z = (((∑ i ∈ range n, s i / (z.re+a i)) / (n:ℝ) : ℝ) : ℂ) := by
  rw [opt,T_real a s n hz]
  push_cast
  rfl

/-- T cannot vanish at a regular root. Its imaginary part vanishes
only on the real axis, where the second reciprocal sum is positive. -/
theorem opt_ne (hn : 0 < n) (hs : ∀ i, 0 < s i)
    (hr : Regular n a z) (hf : funScore n a s z = 0) : opt n a s z ≠ 0 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply div_ne_zero _ nn
  intro he
  let w := fun i ↦ s i / Complex.normSq (z+a i)
  have hw : 0 < ∑ i ∈ range n, w i :=
    sum_pos (fun i hi ↦ div_pos (hs i) (Complex.normSq_pos.mpr (hr i hi)))
      ⟨0,mem_range.mpr hn⟩
  have hi : (T n a s z).im = -(∑ i ∈ range n, w i)*z.im := by
    rw [T,Complex.im_sum,neg_mul,sum_mul,← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [w,Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_im]
    ring
  rw [he,Complex.zero_im] at hi
  have hz : z.im = 0 := (mul_eq_zero.mp hi.symm).resolve_left (neg_ne_zero.mpr hw.ne')
  have hpos : 0 < ∑ i ∈ range n, s i / (z.re + a i)^2 := by
    apply sum_pos _ ⟨0,mem_range.mpr hn⟩
    intro i hi'
    apply div_pos (hs i)
    apply sq_pos_of_ne_zero
    have hh := hr i hi'
    rw [as_real hz,← Complex.ofReal_add] at hh
    exact Complex.ofReal_ne_zero.mp hh
  unfold funScore at hf
  unfold T at he
  rw [he,zero_mul,sub_zero,as_real hz] at hf
  apply (Complex.ofReal_ne_zero.mpr hpos.ne')
  push_cast
  exact (mul_eq_zero.mp hf).resolve_left nn

end DegreeInvariants.Covariance
