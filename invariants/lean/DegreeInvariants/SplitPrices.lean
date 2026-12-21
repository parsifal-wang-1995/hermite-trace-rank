module

public import DegreeInvariants.MatrixSubmodular

/-!
# Separated groups of coordinates have no mixed price difference

Each coordinate on the higher side wins every possible comparison
against one on the lower side, even after the permitted shifts.
Ties in a small rectangle therefore belong to a single group.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Filter Topology Finset
open scoped Classical

variable {Q : ℝ} {D : ℕ} {J : Type} {H : Set J} {x y z w : J → ℝ}

theorem across (hq : 1 < Q) (hx : pos x) (sep : split (Q^D) H x) {i j : J}
    (hi : i ∈ H) (hj : j ∉ H) (k l : Steps D) :
    factor Q l * x j < factor Q k * x i := by
  have lo : (Q^D)⁻¹ ≤ factor Q k := by
    rw [factor,← zpow_natCast,← zpow_neg]
    exact zpow_le_zpow_right₀ hq.le (mem_Icc.mp k.property).1
  have up : factor Q l ≤ 1 :=
    zpow_le_one_of_nonpos₀ hq.le (mem_Icc.mp l.property).2
  have e := sep i hi j hj
  refine lt_of_le_of_lt (mul_le_of_le_one_left (hx j).le up) ?_
  exact lt_of_lt_of_le ((lt_inv_mul_iff₀ (pow_pos (zero_lt_one.trans hq) _)).mpr e)
    (mul_le_mul_of_nonneg_right lo (hx i).le)

theorem same_side (hq : 1 < Q) (hx : pos x) (sep : split (Q^D) H x)
    {i j : J} {k l : Steps D} (h : factor Q k*x i = factor Q l*x j) :
    (i ∈ H ∧ j ∈ H) ∨ (i ∉ H ∧ j ∉ H) := by
  by_cases hi : i ∈ H
  · exact .inl ⟨hi,Classical.byContradiction fun hj ↦ (across hq hx sep hi hj k l).ne h.symm⟩
  exact .inr ⟨hi,fun hj ↦ (across hq hx sep hj hi l k).ne h⟩

variable [Fintype J]

theorem split_pair (hq : 1 < Q) (hx : pos x) (sep : split (Q^D) H x)
    (a b : ℝ × ℝ → J → ℝ) (p : ℝ × ℝ)
    (ca : ∀ i, Continuous (fun z ↦ a z i)) (cb : ∀ i, Continuous (fun z ↦ b z i))
    (ea : a p = x) (eb : b p = x)
    (left : ∀ z, (∀ i ∈ H, a z i = x i) ∨ (∀ i ∈ H, b z i = x i))
    (right : ∀ z, (∀ i ∉ H, a z i = x i) ∨ (∀ i ∉ H, b z i = x i)) :
    ∀ᶠ z in 𝓝 p, Compatible Q D (a z) (b z) := by
  apply close_comparisons _ _ _ ca cb (ea.trans eb.symm)
  intro i j k l he z lt
  rw [ea] at he
  have h : (a z i = x i ∧ a z j = x j) ∨ (b z i = x i ∧ b z j = x j) := by
    rcases same_side hq hx sep he with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact (left z).imp (fun e ↦ ⟨e i hi,e j hj⟩) (fun e ↦ ⟨e i hi,e j hj⟩)
    exact (right z).imp (fun e ↦ ⟨e i hi,e j hj⟩) (fun e ↦ ⟨e i hi,e j hj⟩)
  rcases h with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [hi,hj] at lt
    exact (lt.ne he).elim
  rw [hi,hj,he]

theorem split_corner (hq : 1 < Q) (s t : ℝ) (hx : pos (tile H x y s t))
    (sep : split (Q^D) H (tile H x y s t)) :
    ∀ᶠ a : ℝ × ℝ in 𝓝 (s,t),
      Compatible Q D (tile H x y (min s a.1) (min t a.2))
        (tile H x y (max s a.1) (max t a.2)) ∧
      Compatible Q D (tile H x y (min s a.1) (max t a.2))
        (tile H x y (max s a.1) (min t a.2)) := by
  apply Eventually.and
  · refine split_pair hq hx sep (fun a ↦ tile H x y (min s a.1) (min t a.2))
      (fun a ↦ tile H x y (max s a.1) (max t a.2)) (s,t)
      (tile_cont H x y (continuous_const.min continuous_fst) (continuous_const.min continuous_snd))
      (tile_cont H x y (continuous_const.max continuous_fst) (continuous_const.max continuous_snd))
      (by simp) (by simp) ?_ ?_
    · intro z
      rcases le_total s z.1 with h|h
      · left; intro i hi; simp [tile,hi,min_eq_left h]
      right; intro i hi; simp [tile,hi,max_eq_left h]
    intro z
    rcases le_total t z.2 with h|h
    · left; intro i hi; simp [tile,hi,min_eq_left h]
    right; intro i hi; simp [tile,hi,max_eq_left h]
  refine split_pair hq hx sep (fun a ↦ tile H x y (min s a.1) (max t a.2))
    (fun a ↦ tile H x y (max s a.1) (min t a.2)) (s,t)
    (tile_cont H x y (continuous_const.min continuous_fst) (continuous_const.max continuous_snd))
    (tile_cont H x y (continuous_const.max continuous_fst) (continuous_const.min continuous_snd))
    (by simp) (by simp) ?_ ?_
  · intro z
    rcases le_total s z.1 with h|h
    · left; intro i hi; simp [tile,hi,min_eq_left h]
    right; intro i hi; simp [tile,hi,max_eq_left h]
  intro z
  rcases le_total t z.2 with h|h
  · right; intro i hi; simp [tile,hi,min_eq_left h]
  left; intro i hi; simp [tile,hi,max_eq_left h]

end DegreeInvariants.Grid
