module

public import DegreeInvariants.ScoreSolutions
public import DegreeInvariants.PencilSamples

/-!
# Excluding the missing projective direction

When y=0 both score equations can only hold if the centered mixed
moment of the pole parameters and the sample vanishes. On our family
the last entry dominates, so the rescaled moment tends to n−1.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Filter Finset Topology

variable {a s : ℕ → ℝ} {n m : ℕ}

def moment (n : ℕ) (a s : ℕ → ℝ) :=
  (n:ℝ) * (∑ i ∈ range n, a i * s i) - (∑ i ∈ range n, a i) * (∑ i ∈ range n, s i)

theorem no_infinity (hn : 0 < n) (h : moment n a s ≠ 0) {x y : ℂ}
    (hc : Critical n a s x y) : y ≠ 0 := by
  rintro rfl
  obtain ⟨hdet,h₁,h₂⟩ := hc
  have hx : x ≠ 0 := by simpa [sig] using hdet 0 (mem_range.mpr hn)
  have he (i : ℕ) : x^2 * grad a s x 0 i = s i - x := by
    simp only [grad,sig,mul_zero,add_zero]
    field_simp
  have hsum : (∑ i ∈ range n, (s i:ℂ)) = (n:ℂ) * x := by
    have hu := congrArg (fun y ↦ x^2*y) h₁
    simp only [mul_sum,he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_zero] at hu
    exact sub_eq_zero.mp hu
  have hprod : (∑ i ∈ range n, (a i:ℂ)*s i) = (∑ i ∈ range n, (a i:ℂ))*x := by
    have hu := congrArg (fun y ↦ x^2*y) h₂
    have hw (i : ℕ) : x^2 * ((a i:ℂ)*grad a s x 0 i) = (a i:ℂ)*s i - a i*x := by
      rw [mul_left_comm,he,mul_sub]
    simp only [mul_sum,hw,sum_sub_distrib,← sum_mul,mul_zero] at hu
    exact sub_eq_zero.mp hu
  apply Complex.ofReal_ne_zero.mpr h
  unfold moment
  push_cast
  rw [hsum,hprod]
  ring

private theorem top_sum (n k : ℕ) (f : ℝ → ℕ → ℝ)
    (h : ∀ i < n+1, Tendsto (fun t : ℝ ↦ t^k * f t i)
      (𝓝[>] 0) (𝓝 (if i = n then 1 else 0))) :
    Tendsto (fun t : ℝ ↦ t^k * ∑ i ∈ range (n+1), f t i) (𝓝[>] 0) (𝓝 1) := by
  have he := tendsto_finsetSum (range (n+1)) fun i hi ↦ h i (mem_range.mp hi)
  simpa [mul_sum] using he

private theorem tend_monomial (k l i n : ℕ) (c : ℝ)
    (h : i = n → k = l ∧ c = 1) (h' : i ≠ n → l < k) :
    Tendsto (fun t : ℝ ↦ t^k * (c/t^l)) (𝓝[>] 0) (𝓝 (if i = n then 1 else 0)) := by
  have he : (k-l : ℕ) ≠ 0 ∨ i = n := by by_cases e : i = n <;> simp_all; omega
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : c * (0:ℝ)^(k-l) = if i = n then 1 else 0 := by
    split
    · rename_i e
      rw [(h e).1,(h e).2]
      simp
    · rename_i e
      rw [zero_pow (he.resolve_right e),mul_zero]
  have hle : l ≤ k := by by_cases e : i = n <;> simp_all; omega
  rw [← hz]
  apply ((ht.pow (k-l)).const_mul c).congr'
  filter_upwards [positive_scale] with t ht'
  rw [pow_sub₀ t ht'.ne' hle]
  ring

theorem moment_separates (r : ℕ) (h : m+1 < n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), moment n (poles t) (sample m (coeff n m r) t) ≠ 0 := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let c := coeff (N+1) m r
  have hc : c N = 1 := by
    cases N with
    | zero => rfl
    | succ j => simp [c,coeff,show ¬j+1 ≤ m by omega]
  have ha := top_sum N (2*N) poles (by
    intro i hi
    simp only [poles,← one_div]
    exact tend_monomial _ _ _ _ _ (by intro e; simp [e]) (by omega))
  have hs := top_sum N N (sample m c) (by
    intro i hi
    exact tend_monomial _ _ _ _ _ (by intro e; subst i; simp [hc,max_eq_left (by omega : m ≤ N)])
      (by omega))
  have hm := top_sum N (3*N) (fun t i ↦ poles t i * sample m c t i) (by
    intro i hi
    have he (t : ℝ) : poles t i * sample m c t i = c i / t^(2*i+max i m) := by
      rw [poles,sample,pow_add,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
      ring
    simp_rw [he]
    exact tend_monomial _ _ _ _ _ (by intro e; subst i; exact ⟨by omega,hc⟩) (by omega))
  have hl := (hm.const_mul ((N+1:ℕ):ℝ)).sub (ha.mul hs)
  have hn : 1 < ((N+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < N+1)
  filter_upwards [hl.eventually_ne (show ((N+1:ℕ):ℝ)*1 - 1*1 ≠ 0 by linarith)] with t ht
  have he : t^(3*N) = t^(2*N)*t^N := by rw [← pow_add,show 3*N = 2*N+N by omega]
  intro hz
  apply ht
  change moment (N+1) (poles t) (sample m c t) = 0 at hz
  unfold moment at hz
  rw [he]
  linear_combination (norm := ring) t^(2*N)*t^N * hz

end DegreeInvariants.Covariance
