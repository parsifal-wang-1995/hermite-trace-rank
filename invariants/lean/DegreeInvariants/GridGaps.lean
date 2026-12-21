module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A missing interval in a finite vector of prices

If a coordinate lies more than n multiplicative steps from a
boundary, the intervening n intervals cannot all be occupied.
The reverse test is the same assertion on reciprocals.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Filter Topology

variable {I : Type} [Fintype I] {R a b : ℝ} {x : I → ℝ}

theorem left_gap (ha : 0 < a) (hr : 1 ≤ R) {i : I}
    (hi : a * R ^ Fintype.card I < x i) :
    ∃ t : ℝ, a ≤ t ∧ t * R < x i ∧ ∀ j, x j ≤ t ∨ t * R < x j := by
  by_contra! h
  let n := Fintype.card I
  have lo (k : Fin n) : a ≤ a * R ^ k.val := le_mul_of_one_le_right ha.le
    (one_le_pow₀ hr)
  have hi' (k : Fin n) : a * R ^ k.val * R < x i := by
    rw [mul_assoc,← pow_succ]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr k.isLt) ha.le).trans_lt hi
  choose f h1 h2 using fun k : Fin n ↦ h _ (lo k) (hi' k)
  have lt (k l : Fin n) (e : k < l) : x (f k) < x (f l) := by
    apply lt_of_le_of_lt _ (h1 l)
    refine (h2 k).trans ?_
    rw [mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr e) ha.le
  have inj : Function.Injective f := fun k l eq ↦ by
    rcases lt_trichotomy k l with e|e|e
    · exact ((lt k l e).ne (congrArg x eq)).elim
    · exact e
    exact ((lt l k e).ne (congrArg x eq.symm)).elim
  obtain ⟨k,hk⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,Fintype.card_fin n⟩).2 i
  exact (hi' k).not_ge (hk ▸ h2 k)

theorem right_gap (hb : 0 < b) (hr : 1 ≤ R) (hx : ∀ j, 0 < x j) {i : I}
    (hi : x i * R ^ Fintype.card I < b) :
    ∃ t : ℝ, t ≤ b ∧ x i * R < t ∧ ∀ j, t ≤ x j ∨ x j * R < t := by
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have h : b⁻¹ * R ^ Fintype.card I < (x i)⁻¹ := by
    rw [inv_mul_lt_iff₀ hb,← div_eq_mul_inv,lt_div_iff₀ (hx i),mul_comm]
    exact hi
  obtain ⟨t,ht,hi',hgap⟩ := left_gap (x := fun k ↦ (x k)⁻¹) (i := i) (inv_pos.mpr hb) hr h
  have ht' := (inv_pos.mpr hb).trans_le ht
  have eq (j : I) : t * R < (x j)⁻¹ → x j * R < t⁻¹ := by
    intro e
    rw [← one_div,lt_div_iff₀ (hx j)] at e
    rw [← one_div,lt_div_iff₀ ht']
    exact (show x j * R * t = t * R * x j by ring).trans_lt e
  refine ⟨t⁻¹,by simpa using (inv_le_inv₀ ht' (inv_pos.mpr hb)).mpr ht,eq i hi',?_⟩
  intro j
  rcases hgap j with hj|hj
  · left
    simpa using (inv_le_inv₀ ht' (inv_pos.mpr (hx j))).mpr hj
  exact .inr (eq _ hj)

def pos (x : I → ℝ) := ∀ i, 0 < x i

def along (x y : I → ℝ) (s : ℝ) (i : I) := (1-s) * x i + s * y i

omit [Fintype I] in
theorem along_between {x y : I → ℝ} {s : ℝ} (hs : 0 < s) (hs' : s < 1) (i : I) :
    min (x i) (y i) ≤ along x y s i ∧ along x y s i ≤ max (x i) (y i) := by
  unfold along
  rcases le_total (x i) (y i) with e|e
  · rw [min_eq_left e,max_eq_right e]
    constructor <;> nlinarith
  rw [min_eq_right e,max_eq_left e]
  constructor <;> nlinarith

omit [Fintype I] in
theorem along_pos {x y : I → ℝ} (hx : pos x) (hy : pos y) {s : ℝ} (hs : 0 < s)
    (hs' : s < 1) : pos (along x y s) :=
  fun i ↦ (lt_min (hx i) (hy i)).trans_le (along_between hs hs' i).1

theorem close_step (x y : I → ℝ) (r t : ℝ) (s : Set I)
    (h : ∀ i ∈ s, r * x i < t) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ i ∈ s, r * along x y d i < t := by
  have he : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i ∈ s, r * along x y d i < t := by
    apply (eventually_all_finite (Set.toFinite s)).mpr
    intro i hi
    have ct : Continuous (fun d ↦ r * along x y d i) := by
      unfold along
      exact continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
    exact (ct.tendsto 0).eventually (gt_mem_nhds (by simpa [along] using h i hi))
  have ea : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  exact (ea.and (((gt_mem_nhds zero_lt_one).and he).filter_mono nhdsWithin_le_nhds)).exists

end DegreeInvariants.Grid
