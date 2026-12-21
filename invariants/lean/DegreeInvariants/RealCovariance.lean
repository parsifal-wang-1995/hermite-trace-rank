module

public import DegreeInvariants.Census

/-!
# All real and positive counts on a single covariance pencil

An attainability result for the problem of Coons, Marigliano and Ruddy
at the end of arXiv:1909.04553. For every n ≥ 2 and all sufficiently
large integer b, fix the diagonal model xI + y diag(b^(4i)), 0 ≤ i < n.
Every permitted pair occurs with positive rational diagonal data.
The statement counts solutions of the two rational score equations.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Filter Topology

def ratioQ (n r j : ℕ) : ℚ := if j ≤ r then 1 / (100*n^2) else 1/j

def coeffQ (n m r : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => if j+1 ≤ m then
      (∏ i ∈ Finset.range j, (1+ratioQ n r (i+1))) * ratioQ n r (j+1) else 1

def rationalSample (n m r b i : ℕ) : ℚ :=
  coeffQ n m r i / (((b:ℚ)^2)⁻¹ ^ (max i m))

theorem cast_sample (n m r b : ℕ) :
    (fun i ↦ (rationalSample n m r b i : ℝ)) =
      sample m (coeff n m r) ((b:ℝ)^2)⁻¹ := by
  have he (j : ℕ) : (ratioQ n r j : ℝ) = ratio n r j := by
    unfold ratioQ ratio smallRatio
    split <;> push_cast <;> rfl
  have hc (i : ℕ) : (coeffQ n m r i : ℝ) = coeff n m r i := by
    cases i with
    | zero => simp [coeffQ,coeff]
    | succ j =>
      by_cases h : j+1 ≤ m
      · rw [coeffQ,coeff,ite_eq_left h,ite_eq_left h]
        simp [he]
      rw [coeffQ,coeff,ite_eq_right h,ite_eq_right h]
      simp
  funext i
  simp [rationalSample,sample,hc]

theorem cast_poles (b : ℕ) :
    (fun i : ℕ ↦ (b:ℝ)^(4*i)) = poles ((b:ℝ)^2)⁻¹ := by
  funext i
  rw [poles, inv_pow, inv_inv, ← pow_mul,show 4*i = 2*(2*i) by omega]

def Attained (n b R P : ℕ) : Prop :=
  ∃ s : ℕ → ℚ, (∀ i, 0 < s i) ∧
    Census n (fun i ↦ (b:ℝ)^(4*i)) (fun i ↦ (s i : ℝ)) R P

theorem all_samples (n : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ R P : ℕ, 1 ≤ P → P ≤ R → R ≤ 2*n-3 → Odd P → Odd R →
      Attained n b R P := by
  have ht : Tendsto (fun b : ℕ ↦ ((b:ℝ)^2)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h : ∀ᶠ b : ℕ in atTop, ∀ m ∈ Finset.range n, ∀ r ∈ Finset.range n,
      m+1 < n → r ≤ m → Attained n b (2*n-3-2*m+2*r) (2*n-3-2*m) := by
    refine (eventually_all_finset _).mpr fun m _ ↦ (eventually_all_finset _).mpr fun r _ ↦ ?_
    by_cases h : m+1 < n ∧ r ≤ m
    · filter_upwards [ht.eventually (census_eventually h.1 h.2),ht.eventually positive_scale]
        with b hb hp
      refine fun _ _ ↦ ⟨rationalSample n m r b,fun i ↦ ?_,?_⟩
      · have he := congrFun (cast_sample n m r b) i
        have hs : 0 < (rationalSample n m r b i : ℝ) := by
          rw [he]
          exact div_pos (coeff_pos _ _ (by omega) i) (pow_pos hp _)
        exact_mod_cast hs
      rwa [cast_poles,cast_sample]
    exact Eventually.of_forall fun _ hm hr ↦ (h ⟨hm,hr⟩).elim
  filter_upwards [h] with b hb
  intro R P hp hr hR ho ho'
  rw [Nat.odd_iff] at ho ho'
  let m := (2*n-3-P)/2
  let r := (R-P)/2
  have h₁ := hb m (Finset.mem_range.mpr (by unfold m; omega))
    r (Finset.mem_range.mpr (by unfold r; omega))
    (by unfold m; omega) (by unfold m r; omega)
  rw [show 2*n-3-2*m+2*r = R by unfold m r; omega,
    show 2*n-3-2*m = P by unfold m; omega] at h₁
  exact h₁

/-- The pencil is chosen before either count, and only the positive
sample is allowed to depend on them. -/
theorem one_pencil (n : ℕ) (hn : 2 ≤ n) :
    ∃ b : ℕ, 1 < b ∧ (∀ R P : ℕ, 1 ≤ P → P ≤ R → R ≤ 2*n-3 → Odd P → Odd R →
      ∃ s : ℕ → ℚ, (∀ i, 0 < s i) ∧
        Census n (fun i ↦ (b:ℝ)^(4*i)) (fun i ↦ (s i : ℝ)) R P) := by
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop n).and (all_samples n)).exists
  exact ⟨b,by omega,h⟩

end DegreeInvariants.Covariance
