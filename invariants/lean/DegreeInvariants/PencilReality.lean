module

public import DegreeInvariants.ScoreInfinity
public import DegreeInvariants.FaceList

/-!
# Poles and definiteness of each solution

We now pass from the scale and sign of a directional root to signs
of the original diagonal covariances.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Filter Polynomial Topology Finset

variable {n m r k i : ℕ} {a s : ℕ → ℝ} {x y : ℂ} {z : ℝ → ℂ}

theorem scaled_re (hz : Scaled k x z) :
    Tendsto (fun t : ℝ ↦ t^k * (z t).re) (𝓝[>] 0) (𝓝 x.re) := by
  have h := (Complex.continuous_re.tendsto x).comp hz
  simpa only [Function.comp_def, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using h

theorem regular_branch (n : ℕ) (hz : Scaled k x z)
    (hx : x ≠ 0) (hx' : x+1 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Regular n (poles t) (z t) := by
  apply (eventually_all_finset (range n)).mpr
  intro j _
  have h : Scaled (2*j) (-1) (fun t ↦ -(poles t j : ℂ)) := by
    refine (tendsto_const_nhds (x := (-1:ℂ))).congr' ?_
    filter_upwards [positive_scale] with t ht
    simp [poles,ht.ne']
  have hne : x ≠ -1 := fun e ↦ hx' (by simp [e])
  filter_upwards [hz.different h hx (by simp) (Or.inr hne)] with t he
  exact fun e ↦ he (eq_neg_of_add_eq_zero_left e)

theorem positive_direction (hz : Scaled k x z) (hx : 0 < x.re) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (z t).re := by
  filter_upwards [(scaled_re hz).eventually (lt_mem_nhds hx),positive_scale] with t ht hp
  exact pos_of_mul_pos_right ht (by positivity)

def Mixed (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : Prop :=
  ∃ i ∈ range n, ∃ j ∈ range n, z.re + a i < 0 ∧ 0 < z.re + a j

theorem mixed_direction (hn : k+1 < n) (hz : Scaled (2*k) x z) (hx : x.re < -1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Mixed n (poles t) (z t) := by
  have hs := hz.higher (show 2*k < 2*(k+1) by omega)
  have hu := scaled_re hs
  rw [Complex.zero_re] at hu
  filter_upwards [(scaled_re hz).eventually (gt_mem_nhds hx),
    hu.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)), positive_scale]
      with t ht ht' hp
  refine ⟨k,mem_range.mpr (by omega),k+1,mem_range.mpr hn,?_,?_⟩
  · change t^(2*k) * (z t).re < -1 at ht
    rw [poles]
    field_simp
    linarith
  change -1 < t^(2*(k+1)) * (z t).re at ht'
  rw [poles]
  field_simp
  linarith

def point (n : ℕ) (a s : ℕ → ℝ) (w : ℂ) : ℂ × ℂ :=
  (w * opt n a s w, opt n a s w)

def RealPoint (v : ℂ × ℂ) : Prop := v.1.im = 0 ∧ v.2.im = 0
def PositivePoint (n : ℕ) (a : ℕ → ℝ) (v : ℂ × ℂ) : Prop :=
  RealPoint v ∧ Feasible n a v.1 v.2

theorem point_real_iff (hn : opt n a s x ≠ 0) :
    RealPoint (point n a s x) ↔ x.im = 0 := by
  constructor
  · rintro ⟨hu,hv⟩
    change (x * opt n a s x).im = 0 at hu
    change (opt n a s x).im = 0 at hv
    have hre : (opt n a s x).re ≠ 0 := by
      intro e
      exact hn (Complex.ext e hv)
    rw [Complex.mul_im,hv,mul_zero,zero_add] at hu
    exact (mul_eq_zero.mp hu).resolve_right hre
  intro he
  have hy : (opt n a s x).im = 0 := by rw [opt_real a s n he,Complex.ofReal_im]
  simp [RealPoint,point,Complex.mul_im,he,hy]

theorem point_positive (hn : 0 < n) (ha : ∀ i, 0 < a i) (hs : ∀ i, 0 < s i)
    (hi : x.im = 0) (hr : 0 < x.re) :
    PositivePoint n a (point n a s x) := by
  have hp : 0 < (opt n a s x).re := by
    rw [opt_real a s n hi, Complex.ofReal_re]
    exact div_pos (sum_pos (fun i _ ↦ div_pos (hs i) (add_pos hr (ha i)))
      ⟨0,mem_range.mpr hn⟩) (by positivity)
  have hy : (opt n a s x).im = 0 := by rw [opt_real a s n hi,Complex.ofReal_im]
  refine ⟨⟨by simp [point,Complex.mul_im,hi,hy],hy⟩,?_⟩
  intro i _
  simp only [point,sig_at,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    hy,hi,Complex.ofReal_im,Complex.ofReal_re]
  simpa using mul_pos (add_pos hr (ha i)) hp

theorem not_positive_mixed (s : ℕ → ℝ) (h : Mixed n a x) :
    ¬ PositivePoint n a (point n a s x) := by
  obtain ⟨i,hi,j,hj,hl,hr⟩ := h
  rintro ⟨⟨_,hy⟩,hf⟩
  change (opt n a s x).im = 0 at hy
  have he (k : ℕ) (hk : k ∈ range n) : 0 < (x.re+a k) * (opt n a s x).re := by
    simpa [point,sig_at,Complex.mul_re,hy] using (hf k hk).2
  have hp := pos_of_mul_pos_right (he j hj) hr.le
  exact (mul_neg_of_neg_of_pos hl hp).not_ge (he i hi).le

theorem all_signs (hn : m+1 < n) (hr : r ≤ m)
    (hz : Scaled (tier m i) x z) (h : Mark m r i x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (i < 2*r → Mixed n (poles t) (z t)) ∧
      (2*m ≤ i → 0 < (z t).re) := by
  by_cases hi : i < 2*r
  · rw [tier,ite_eq_left (by omega : i < 2*m)] at hz
    filter_upwards [mixed_direction (by omega : i/2+1+1 < n) hz (h.2.1 hi)] with t ht
    exact ⟨fun _ ↦ ht,fun he ↦ by omega⟩
  by_cases hi' : 2*m ≤ i
  · filter_upwards [positive_direction hz (h.2.2 hi')] with t ht
    exact ⟨fun he ↦ (hi he).elim,fun _ ↦ ht⟩
  exact Eventually.of_forall fun _ ↦ ⟨fun he ↦ (hi he).elim,fun he ↦ (hi' he).elim⟩

end DegreeInvariants.Covariance
