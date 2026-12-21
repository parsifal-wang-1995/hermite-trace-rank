module

public import DegreeInvariants.GridGaps

/-!
# Clipping cannot change a central threshold

A convex submodular objective is assumed to split into two
independent terms whenever its coordinates have a strict gap of
factor R. Neither the optimum nor a slope bound is supplied by the box.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid

variable {I : Type}

def split (R : ℝ) (H : Set I) (x : I → ℝ) : Prop :=
  ∀ i ∈ H, ∀ j ∉ H, R * x j < x i

structure Geometry (F : (I → ℝ) → ℝ) (R : ℝ) : Prop where
  factor : 1 ≤ R
  sub : ∀ x y, pos x → pos y → F (x ⊓ y) + F (x ⊔ y) ≤ F x + F y
  descent : ∀ x y, pos x → pos y → F y < F x → ∀ s, 0 < s → s < 1 → F (along x y s) < F x
  separate : ∀ (H : Set I) x y z w,
    pos x → pos y → pos z → pos w →
    split R H x → split R H y → split R H z → split R H w →
    (∀ i ∈ H, x i = z i ∧ y i = w i) → (∀ i ∉ H, x i = y i ∧ z i = w i) →
      F x + F w = F y + F z

structure Minima (F : (I → ℝ) → ℝ) (l r : ℝ) (v u : I → ℝ) : Prop where
  left : 0 < l
  positive : pos v
  global : ∀ x, pos x → x ≠ v → F v < F x
  inside : ∀ i, l ≤ u i ∧ u i ≤ r
  box : ∀ x, (∀ i, l ≤ x i ∧ x i ≤ r) → F u ≤ F x

variable {F : (I → ℝ) → ℝ} {R l r : ℝ} {v u : I → ℝ}

theorem Minima.pos_box (h : Minima F l r v u) : pos u :=
  fun i ↦ h.left.trans_le (h.inside i).1

theorem pos_min {x y : I → ℝ} (hx : pos x) (hy : pos y) : pos (x ⊓ y) :=
  fun i ↦ lt_min (hx i) (hy i)

theorem pos_max {x y : I → ℝ} (hx : pos x) : pos (x ⊔ y) :=
  fun i ↦ (hx i).trans_le (le_max_left _ _)

variable [Fintype I]
namespace Geometry
variable (g : Geometry F R) (m : Minima F l r v u)
include g m

/-- A price higher than the global one must be near the lower wall. -/
theorem from_left {i : I} (hi : l * R ^ Fintype.card I < u i) : u i ≤ v i := by
  classical
  by_contra! h
  obtain ⟨t,ht,ht',gap⟩ := left_gap m.left g.factor hi
  let H := {j | t*R < u j}
  let z := fun j ↦ if j ∈ H then u j else min (u j) (v j)
  have high (j) (hj : j ∈ H) : z j = u j := ite_eq_left hj
  have low (j) (hj : j ∉ H) : z j = min (u j) (v j) := ite_eq_right hj
  have hz : pos z := by
    intro j
    by_cases hj : j ∈ H
    · rw [high j hj]; exact m.pos_box j
    rw [low j hj]; exact lt_min (m.pos_box j) (m.positive j)
  have diff : z ⊔ v ≠ v := by
    intro e
    have hle : z i ≤ v i := (le_sup_left (a := z) (b := v) i).trans_eq (congrFun e i)
    exact h.not_ge ((high i ht').symm.trans_le hle)
  have less : F (z ⊓ v) < F z := by
    have h1 := g.sub z v hz m.positive
    have h2 := m.global _ (pos_max hz) diff
    linarith
  obtain ⟨s,hs,hs',stay⟩ := close_step z (z ⊓ v) (-1) (-(t*R)) H (by
    intro j hj
    rw [high j hj]
    change t * R < u j at hj
    linarith)
  let w := along z (z ⊓ v) s
  let y := fun j ↦ if j ∈ H then w j else u j
  have hw := along_pos hz (pos_min hz m.positive) hs hs'
  have changeH (j) (hj : j ∈ H) : t * R < w j := by
    have hh := stay j hj
    change t * R < along z (z ⊓ v) s j
    linarith
  have still (j) (hj : j ∉ H) : z j = w j := by
    have e : z j ≤ v j := (low j hj).trans_le (min_le_right _ _)
    simp only [w,along,Pi.inf_apply,inf_eq_left.mpr e]
    ring
  have hyv (j) : l ≤ y j ∧ y j ≤ r := by
    by_cases hj : j ∈ H
    · simp only [y,ite_eq_left hj]
      have l' := ht.trans (le_mul_of_one_le_right (m.left.trans_le ht).le g.factor)
      have less' : w j ≤ z j := by
        refine (along_between hs hs' j).2.trans ?_
        exact max_le le_rfl inf_le_left
      exact ⟨l'.trans (changeH j hj).le,less'.trans ((high j hj).trans_le (m.inside j).2)⟩
    simpa [y,hj] using m.inside j
  have sep (x : I → ℝ) (hh : ∀ j ∈ H, t*R < x j) (hl : ∀ j ∉ H, x j ≤ u j) :
      split R H x := by
    intro a ha b hb
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ((hl b hb).trans ((gap b).resolve_right hb))
      (zero_le_one.trans g.factor)).trans_lt (hh a ha)
  have eq := g.separate H u y z w m.pos_box (fun j ↦ m.left.trans_le (hyv j).1) hz hw
    (sep u (fun _ hj ↦ hj) (fun _ _ ↦ le_rfl))
    (sep y (by intro j hj; simpa [y,hj] using changeH j hj) (by intro j hj; simp [y,hj]))
    (sep z (fun j hj ↦ (show t*R < u j from hj).trans_eq (high j hj).symm)
      (fun j hj ↦ (low j hj).trans_le (min_le_left _ _)))
    (sep w changeH (fun j hj ↦ (still j hj).symm.trans_le
      ((low j hj).trans_le (min_le_left _ _))))
    (fun j hj ↦ ⟨(high j hj).symm,ite_eq_left hj⟩)
    (fun j hj ↦ ⟨(ite_eq_right hj).symm,still j hj⟩)
  have hh : F w < F z := g.descent _ _ hz (pos_min hz m.positive) less s hs hs'
  linarith [m.box y hyv]

/-- The symmetric statement across the upper wall. -/
theorem from_right {i : I} (hi : u i * R ^ Fintype.card I < r) : v i ≤ u i := by
  classical
  by_contra! h
  have hr := (m.pos_box i).trans_le (m.inside i).2
  obtain ⟨t,ht,ht',gap⟩ := right_gap hr g.factor m.pos_box hi
  let H := {j | t ≤ u j}
  let z := fun j ↦ if j ∈ H then max (u j) (v j) else u j
  have high (j) (hj : j ∈ H) : z j = max (u j) (v j) := ite_eq_left hj
  have low (j) (hj : j ∉ H) : z j = u j := ite_eq_right hj
  have hz : pos z := by
    intro j
    by_cases hj : j ∈ H
    · rw [high j hj]; exact (m.pos_box j).trans_le (le_max_left _ _)
    rw [low j hj]; exact m.pos_box j
  have diff : z ⊓ v ≠ v := by
    intro e
    have hle : v i ≤ z i := (congrFun e i).symm.trans_le (inf_le_left (a := z) (b := v) i)
    have hn : i ∉ H := not_le.mpr
      ((le_mul_of_one_le_right (m.pos_box i).le g.factor).trans_lt ht')
    exact h.not_ge (hle.trans_eq (low i hn))
  have less : F (z ⊔ v) < F z := by
    have h1 := g.sub z v hz m.positive
    have h2 := m.global _ (pos_min hz m.positive) diff
    linarith
  obtain ⟨s,hs,hs',stay⟩ := close_step z (z ⊔ v) R t Hᶜ (by
    intro j hj
    rw [low j hj,mul_comm]
    exact (gap j).resolve_left hj)
  let w := along z (z ⊔ v) s
  let y := fun j ↦ if j ∈ H then u j else w j
  have hw := along_pos hz (pos_max (y := v) hz) hs hs'
  have changeL (j) (hj : j ∉ H) : R * w j < t := stay j hj
  have still (j) (hj : j ∈ H) : z j = w j := by
    have e : v j ≤ z j := (le_max_right _ _).trans_eq (high j hj).symm
    simp only [w,along,Pi.sup_apply,sup_eq_left.mpr e]
    ring
  have hyv (j) : l ≤ y j ∧ y j ≤ r := by
    by_cases hj : j ∈ H
    · simpa [y,hj] using m.inside j
    simp only [y,ite_eq_right hj]
    have more : z j ≤ w j := by
      refine le_trans ?_ (along_between hs hs' j).1
      exact le_min le_rfl le_sup_left
    have hh : w j ≤ R * w j := le_mul_of_one_le_left (hw j).le g.factor
    exact ⟨(m.inside j).1.trans ((low j hj).symm.trans_le more),
      hh.trans ((changeL j hj).le.trans ht)⟩
  have sep (x : I → ℝ) (hh : ∀ j ∈ H, u j ≤ x j) (hl : ∀ j ∉ H, R*x j < t) :
      split R H x := by
    intro a ha b hb
    exact (hl b hb).trans_le ((show t ≤ u a from ha).trans (hh a ha))
  have huL (j) (hj : j ∉ H) : R * u j < t := by
    rw [mul_comm]
    exact (gap j).resolve_left hj
  have hzH (j) (hj : j ∈ H) : u j ≤ z j := (le_max_left _ _).trans_eq (high j hj).symm
  have eq := g.separate H u z y w m.pos_box hz (fun j ↦ m.left.trans_le (hyv j).1) hw
    (sep u (fun _ _ ↦ le_rfl) huL)
    (sep z hzH (by intro j hj; rw [low j hj]; exact huL j hj))
    (sep y (by intro j hj; simp [y,hj]) (by intro j hj; simpa [y,hj] using changeL j hj))
    (sep w (fun j hj ↦ (hzH j hj).trans_eq (still j hj)) changeL)
    (fun j hj ↦ ⟨(ite_eq_left hj).symm,still j hj⟩)
    (fun j hj ↦ ⟨(low j hj).symm,ite_eq_right hj⟩)
  have hh : F w < F z := g.descent _ _ hz (pos_max hz) less s hs hs'
  linarith [m.box y hyv]

theorem threshold {t : ℝ} (hl : l * R ^ Fintype.card I < t)
    (hr : t * R ^ Fintype.card I < r) (i : I) :
    t < u i ↔ t < v i := by
  refine ⟨fun hu ↦ hu.trans_le (g.from_left m (hl.trans hu)),fun hv ↦ ?_⟩
  by_contra! h
  have hn := pow_nonneg (zero_le_one.trans g.factor) (Fintype.card I)
  have hb := (mul_le_mul_of_nonneg_right h hn).trans_lt hr
  exact hv.not_ge ((g.from_right m hb).trans h)

end Geometry
end DegreeInvariants.Grid
