module

public import DegreeInvariants.GaussianFaces

/-!
# The two types of quadratic faces

Small positive ratios give two simple real roots to the left of -1.
The other ratio gives a nonreal conjugate pair.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Set
open scoped ComplexConjugate

def smallRatio (n : ℕ) : ℝ := 1 / (100 * n^2)

def kind (r : Prop) (x : ℂ) : Prop :=
  x ≠ 0 ∧ x+1 ≠ 0 ∧ (x.im = 0 ↔ r) ∧ (r → x.re < -1)

def Pair (n j : ℕ) (δ : ℝ) (r : Prop) : Prop :=
  ∃ x y : ℂ, x ≠ y ∧ kind r x ∧ kind r y ∧
    quadratic n j δ x = 0 ∧ quadratic n j δ y = 0

def realQuad (h p δ x : ℝ) :=
  (x+1)*(h*x+h+1) + δ * (h*x^2-p*x)

private theorem signs {p h N : ℝ} (hp : 1 ≤ p) (hh : 1 ≤ h)
    (he : N = p+h+1) :
    let Q := realQuad h p (1/(100*N^2))
    let mid := -1-1/(2*h)
    (-3 : ℝ) < mid ∧ mid < -1 ∧ 0 < Q (-3) ∧ Q mid < 0 ∧ 0 < Q (-1) := by
  have hn : 0 < N := by linarith
  have h' : 0 < h := by linarith
  have hp' : 0 < p := by linarith
  have hs : 1/(2*h) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht : 0 < 1/(2*h) := by positivity
  let x := -1-1/(2*h)
  have h₁ : -3/2 ≤ x := by unfold x; linarith
  have h₂ : x < -1 := by unfold x; linarith
  refine ⟨by change -3 < x; linarith, h₂, ?_, ?_, ?_⟩
  · unfold realQuad
    have := show 0 < 1/(100*N^2) * (h*(-3)^2-p*(-3)) from
      mul_pos (by positivity) (by nlinarith)
    linarith
  · change realQuad h p (1/(100*N^2)) x < 0
    have hmain : (x+1)*(h*x+h+1) = -(1/(4*h)) := by
      unfold x
      field_simp
      ring
    have hm : h*x^2-p*x < 3*N := by
      have hx : x^2 ≤ 9/4 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hx h'.le,mul_le_mul_of_nonneg_left h₁ hp'.le]
    have herr : 1/(100*N^2) * (h*x^2-p*x) < 1/(4*h) := by
      apply (mul_lt_mul_of_pos_left hm (by positivity : 0 < 1/(100*N^2))).trans
      field_simp
      linarith
    rw [realQuad,hmain]
    linarith
  · unfold realQuad
    simp only [neg_add_cancel,zero_mul,zero_add]
    apply mul_pos (by positivity)
    nlinarith

private theorem near_pair {p h N : ℝ} (hp : 1 ≤ p) (hh : 1 ≤ h)
    (he : N = p+h+1) :
    ∃ x y, x < y ∧ y < -1 ∧ realQuad h p (1/(100*N^2)) x = 0 ∧
      realQuad h p (1/(100*N^2)) y = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := signs hp hh he
  have hc : Continuous (realQuad h p (1/(100*N^2))) := by
    unfold realQuad
    fun_prop
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc' h₀.le hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨h₃.le,h₂.le⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc h₁.le hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨h₃.le,h₄.le⟩)
  refine ⟨x,y,lt_of_lt_of_le (lt_of_le_of_ne hx.2 ?_) hy.1,lt_of_le_of_ne hy.2 ?_,ex,ey⟩
  · intro e
    rw [e] at ex
    exact h₃.ne ex
  intro e
  rw [e] at ey
  exact h₄.ne' ey

private theorem real_kind {x : ℝ} (hx : x < -1) : kind True x := by
  refine ⟨Complex.ofReal_ne_zero.mpr (by linarith), ?_, by simp, by simpa⟩
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith

variable {n j : ℕ}

theorem real_pair (hj : 0 < j) (hn : j+1 < n) :
    Pair n j (smallRatio n) True := by
  let p : ℝ := j
  let h : ℝ := (n : ℝ) - j - 1
  have hp : 1 ≤ p := by unfold p; exact_mod_cast (show 1 ≤ j from hj)
  have hh : 1 ≤ h := by
    have : (j : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : j + 2 ≤ n)
    unfold h
    linarith
  have he : (n : ℝ) = p+h+1 := by unfold p h; ring
  obtain ⟨x,y,hxy,hy,hx,hy'⟩ := near_pair hp hh he
  have heq (z : ℝ) : quadratic n j (smallRatio n) z =
      (realQuad h p (1/(100*(n:ℝ)^2)) z : ℂ) := by
    unfold realQuad p h quadratic smallRatio
    push_cast
    ring
  exact ⟨x,y,Complex.ofReal_injective.ne hxy.ne,real_kind (hxy.trans hy), real_kind hy,
    by rw [heq,hx,Complex.ofReal_zero],by rw [heq,hy',Complex.ofReal_zero]⟩

private theorem imaginary_kind {x : ℂ} (h : x.im ≠ 0) : kind False x := by
  constructor
  · rintro e
    simp [e] at h
  constructor
  · intro e
    apply h
    simpa using congrArg Complex.im e
  exact ⟨by simp [h],False.elim⟩

private theorem nonreal_quadratic {h A : ℝ} (hh : 0 < h) (ha : h < A) :
    ∃ x : ℂ, x.im ≠ 0 ∧ (A : ℂ)*x^2+2*h*x+(h+1) = 0 := by
  have hp : 0 < A := hh.trans ha
  have hd : 0 < (h+1)*A-h^2 := by nlinarith
  let b := Real.sqrt ((h+1)*A-h^2)
  have hb : 0 < b := Real.sqrt_pos.mpr hd
  have hb2 : (b:ℂ)^2 = (h+1)*(A:ℂ)-h^2 := by
    exact_mod_cast Real.sq_sqrt hd.le
  let x := ((-h:ℂ)+(b:ℂ)*Complex.I) / A
  refine ⟨x,?_,?_⟩
  · have hi : x.im = b / A := by simp [x,Complex.div_ofReal_im]
    rw [hi]
    exact (div_pos hb hp).ne'
  unfold x
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  linear_combination (norm := ring) (b:ℂ)^2 * Complex.I_sq - hb2

theorem complex_pair (hj : 0 < j) (hn : j+1 < n) :
    Pair n j (1/j) False := by
  let h : ℝ := (n:ℝ)-j-1
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hh : 0 < h := by
    have : (j:ℝ)+1 < n := by exact_mod_cast hn
    unfold h
    linarith
  let A := h*(1+1/(j:ℝ))
  have ha : h < A := by
    unfold A
    nlinarith [mul_pos hh (by positivity : 0 < 1/(j:ℝ))]
  obtain ⟨x,hx,he⟩ := nonreal_quadratic hh ha
  have hx' : (conj x).im ≠ 0 := by simp [hx]
  have heq (z : ℂ) :
      quadratic n j (1/j) z = (A:ℂ)*z^2+2*h*z+(h+1) := by
    have hnz : (j:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold A h quadratic
    push_cast
    field_simp
    ring
  refine ⟨x,conj x,Ne.symm (Complex.conj_eq_iff_im.not.mpr hx),
    imaginary_kind hx,imaginary_kind hx',by rw [heq,he],?_⟩
  rw [heq]
  simpa only [map_add,map_mul,map_pow,map_ofNat,map_one,map_zero,Complex.conj_ofReal] using
    congrArg (starRingEnd ℂ) he

end DegreeInvariants.Covariance
