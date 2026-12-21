module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Nearby roots witnessed by two evaluations

If a bounded-degree sequence, rescaled by any factors, goes to zero
at one point and to a nonzero value at another, it eventually has
a complex root in every neighborhood of the former. The degrees
of the polynomials need not be constant.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Polynomial Filter Topology

private theorem bound_prod (s : Multiset ℂ) (x y : ℂ) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ z ∈ s, ‖y - z‖ ≤ K * ‖x - z‖) :
    ‖(s.map (fun z ↦ y - z)).prod‖ ≤
      K ^ s.card * ‖(s.map (fun z ↦ x - z)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := ih (fun z hz ↦ h z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      norm_mul, norm_mul, Multiset.card_cons, pow_succ]
    apply (mul_le_mul ha hs (norm_nonneg _) (by positivity)).trans_eq
    ring

/-- There is no need for coefficientwise convergence. -/
theorem eval_bound (p : ℂ[X]) {x y : ℂ} {d : ℕ} (hd : p.natDegree ≤ d)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ z ∈ p.roots, ε ≤ dist z x) :
    ‖p.eval y‖ ≤ (1 + dist y x / ε) ^ d * ‖p.eval x‖ := by
  have h₁ : 1 ≤ 1 + dist y x / ε := by
    simpa using (show 0 ≤ dist y x / ε by positivity)
  have hx (z : ℂ) (hz : z ∈ p.roots) : ‖y-z‖ ≤ (1 + dist y x / ε) * ‖x-z‖ := by
    have hh : ε ≤ dist x z := (dist_comm z x) ▸ h z hz
    rw [← dist_eq_norm, ← dist_eq_norm, add_mul, one_mul]
    calc
      _ ≤ dist y x + dist x z := dist_triangle _ _ _
      _ = dist x z + dist y x / ε * ε := by field_simp; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hh (by positivity)) _
  have he := IsAlgClosed.splits p
  rw [he.eval_eq_prod_roots y, he.eval_eq_prod_roots x, norm_mul, norm_mul]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (bound_prod p.roots x y (by positivity) hx).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ ((card_roots' p).trans hd)) (norm_nonneg _))

variable {T : Type*} {l : Filter T} {d : ℕ} {p : T → ℂ[X]} {c : T → ℂ} {x y v : ℂ}

theorem near_zero (hd : ∀ᶠ t in l, (p t).natDegree ≤ d)
    (hx : Tendsto (fun t ↦ c t * (p t).eval x) l (𝓝 0))
    (hy : Tendsto (fun t ↦ c t * (p t).eval y) l (𝓝 v)) (hv : v ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in l, ∃ z ∈ (p t).roots, dist z x < ε := by
  let K := (1 + dist y x / ε) ^ d
  have small := (hx.norm.const_mul K).eventually_lt hy.norm
    (by simpa using (norm_pos_iff.mpr hv))
  filter_upwards [small,hd] with t ht ht'
  by_contra! h
  apply ht.not_ge
  rw [norm_mul, norm_mul, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (eval_bound (p t) ht' hε h) (norm_nonneg _)

open Classical in
private def nearest (p : ℂ[X]) (x : ℂ) : ℂ :=
  if h : p.roots.toFinset.Nonempty then
    (p.roots.toFinset.exists_min_image (fun z ↦ dist z x) h).choose
  else x

private theorem nearest_bound {p : ℂ[X]} {z : ℂ} (hz : z ∈ p.roots) (x : ℂ) :
    nearest p x ∈ p.roots ∧ dist (nearest p x) x ≤ dist z x := by
  classical
  have hz' := Multiset.mem_toFinset.mpr hz
  have h : p.roots.toFinset.Nonempty := ⟨z,hz'⟩
  rw [nearest,dite_eq_left h]
  have H := (p.roots.toFinset.exists_min_image (fun u ↦ dist u x) h).choose_spec
  exact ⟨Multiset.mem_toFinset.mp H.1,
    H.2 z hz'⟩

theorem root_branch (hd : ∀ᶠ t in l, (p t).natDegree ≤ d)
    (hx : Tendsto (fun t ↦ c t * (p t).eval x) l (𝓝 0))
    (hy : Tendsto (fun t ↦ c t * (p t).eval y) l (𝓝 v)) (hv : v ≠ 0) :
    ∃ z : T → ℂ, Tendsto z l (𝓝 x) ∧ ∀ᶠ t in l, z t ∈ (p t).roots := by
  refine ⟨fun t ↦ nearest (p t) x, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [near_zero hd hx hy hv ε hε] with t ht
    obtain ⟨a, ha, h⟩ := ht
    exact (nearest_bound ha x).2.trans_lt h
  filter_upwards [near_zero hd hx hy hv 1 one_pos] with t ht
  obtain ⟨a, ha, _⟩ := ht
  exact (nearest_bound ha x).1

end DegreeInvariants.Covariance
