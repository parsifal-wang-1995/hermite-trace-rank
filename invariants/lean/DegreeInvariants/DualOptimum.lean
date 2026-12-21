module

public import DegreeInvariants.ScalarOptimum
public import DegreeInvariants.GridOptimum

/-!
# From the support envelope to an optimal vector on every finite box

Take a maximum on the closed set of supporting vectors and move
a little towards an arbitrary other vector. The inequality at the
new scalar minimizers, followed by continuity, supplies a tight
linear form at the original minimizers.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Filter Topology Finset

variable {J : Type} [Fintype J] {M : (J → ℝ) → ℝ} {A c : J → ℝ} {Q : ℝ} {K : ℤ}

def response (Q : ℝ) (K : ℤ) (A c : J → ℝ) (i : J) := opt (Q^(-K)) (Q^K) (A i) (c i)
def gain (Q : ℝ) (K : ℤ) (A c : J → ℝ) :=
  ∑ i, term (c i) (A i) (response Q K A c i)

omit [Fintype J] in
theorem response_ct (hq : 0 < Q) (ha : pos A) (i : J) :
    Continuous (fun v : J → ℝ ↦ response Q K A v i) :=
  (opt_cont (zpow_pos hq _) (ha i) _).comp (continuous_apply i)

theorem gain_ct (hq : 0 < Q) (ha : pos A) (K : ℤ) : Continuous (gain Q K A) := by
  apply continuous_finsetSum
  intro i _
  have ct := response_ct (K := K) hq ha i
  exact ((continuous_apply i).mul ct).add
    (continuous_const.div ct (fun _ ↦ (opt_pos (zpow_pos hq _) _ _ _).ne'))

omit [Fintype J] in
theorem response_inside (hq : 1 < Q) (hk : 0 ≤ K) (ha : pos A) (c : J → ℝ) (i : J) :
    Q^(-K) ≤ response Q K A c i ∧ response Q K A c i ≤ Q^K :=
  opt_inside (zpow_pos (zero_lt_one.trans hq) _) (zpow_le_zpow_right₀ hq.le (by omega))
    (ha i) _

theorem max_dominates (hq : 1 < Q) (hk : 0 ≤ K) (ha : pos A) (hc : c ∈ dual M)
    (best : IsMaxOn (gain Q K A) (dual M) c) {d : J → ℝ} (hd : d ∈ dual M) :
    value d (response Q K A c) ≤ value c (response Q K A c) := by
  have hp := zero_lt_one.trans hq
  let Y := fun t ↦ response Q K A (along c d t)
  have ct (i : J) : Continuous (fun t ↦ Y t i) :=
    (response_ct hp ha i).comp (continuous_pi fun _ ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
  have limit (z : J → ℝ) :
      Tendsto (fun t ↦ value z (Y t)) (𝓝[>] 0) (𝓝 (value z (response Q K A c))) := by
    have e : Y 0 = response Q K A c := by simp [Y,show along c d 0 = c from by
      ext i; simp [along]]
    rw [← e]
    exact tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_finsetSum univ fun i _ ↦ continuous_const.mul (ct i)).tendsto 0)
  apply le_of_tendsto_of_tendsto (limit d) (limit c)
  have ea : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ea,(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have upper := best (along_dual hc hd ht ht')
  have low : gain Q K A c ≤ ∑ i, term (c i) (A i) (Y t i) := by
    exact sum_le_sum fun i _ ↦ (opt_balance (zpow_pos hp _) (ha i) (hc.1 i).1).min_box
      (zpow_pos hp _) (response_inside hq hk ha c i) (response_inside hq hk ha (along c d t) i)
  have hh : value (along c d t) (Y t) ≤ value c (Y t) := by
    have aux : (∑ i, term (along c d t i) (A i) (Y t i)) ≤ ∑ i, term (c i) (A i) (Y t i) :=
      upper.trans low
    simp only [term,sum_add_distrib] at aux
    exact le_of_add_le_add_right aux
  rw [along_left] at hh
  change value d (Y t) ≤ value c (Y t)
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith)

omit [Fintype J] in
theorem box_pos {u : J → ℝ} (hq : 0 < Q) (hu : ∀ i, Q^(-K) ≤ u i ∧ u i ≤ Q^K) :
    pos u := fun i ↦ (zpow_pos hq _).trans_le (hu i).1

theorem optimal_box (env : Envelope M) (hq : 1 < Q) (hk : 0 ≤ K) (ha : pos A) :
    ∃ u, (∀ i, Q^(-K) ≤ u i ∧ u i ≤ Q^K) ∧
      (∀ v, (∀ i, Q^(-K) ≤ v i ∧ v i ≤ Q^K) → v ≠ u → problem M A u < problem M A v) ∧
      Support Q K M A u := by
  have hp := zero_lt_one.trans hq
  obtain ⟨b,hb,_⟩ := env (fun _ ↦ 1) (fun _ ↦ one_pos)
  obtain ⟨c,hc,best⟩ := (compact_dual M).exists_isMaxOn ⟨b,hb⟩ (gain_ct hp ha K).continuousOn
  let u := response Q K A c
  have inside := response_inside hq hk ha c
  have posu : pos u := box_pos hp inside
  have tight : value c u = M u := by
    obtain ⟨d,hd,e⟩ := env u posu
    exact le_antisymm (hc.2 u posu) (e.symm.le.trans (max_dominates hq hk ha hc best hd))
  have bal (i) : Balance Q K (u i) (c i) (A i) :=
    opt_balance (zpow_pos hp _) (ha i) (hc.1 i).1
  refine ⟨u,inside,?_,⟨c,hc.2,tight,bal⟩⟩
  intro v hv ne
  obtain ⟨i,hne⟩ := Function.ne_iff.mp ne
  have lt : (∑ j, term (c j) (A j) (u j)) < ∑ j, term (c j) (A j) (v j) :=
    sum_lt_sum (fun j _ ↦ (bal j).min_box (zpow_pos hp _) (inside j) (hv j))
      ⟨i,mem_univ _,(bal i).strict_on_box (zpow_pos hp _) (inside i) (hv i) hne⟩
  simp only [term,sum_add_distrib] at lt
  unfold problem
  rw [← tight]
  exact lt.trans_le (add_le_add (hc.2 _ (box_pos hp hv)) le_rfl)

end DegreeInvariants.Grid
