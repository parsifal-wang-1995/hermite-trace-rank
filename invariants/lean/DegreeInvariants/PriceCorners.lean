module

public import DegreeInvariants.PriceComparison
public import DegreeInvariants.RectangleExtension

/-!
# Local comparison tests at a corner

Only tied comparisons require a proof. On a monotone rectangle
each coordinate at the chosen corner is one of its two extreme
values. Across a strict gap only coordinates on the same axis of
the rectangle can tie.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Filter Topology Finset
open scoped Classical

variable {J : Type} {Q : ℝ} {D : ℕ}

theorem close_comparisons [Fintype J] (a b : ℝ × ℝ → J → ℝ) (p : ℝ × ℝ)
    (ca : ∀ i, Continuous (fun z ↦ a z i)) (cb : ∀ i, Continuous (fun z ↦ b z i))
    (eq : a p = b p)
    (ties : ∀ i j (k l : Steps D), factor Q k * a p i = factor Q l * a p j →
        ∀ z, factor Q k * a z i < factor Q l * a z j →
          factor Q k * b z i ≤ factor Q l * b z j) :
    ∀ᶠ z in 𝓝 p, Compatible Q D (a z) (b z) := by
  unfold Compatible
  simp only [eventually_all]
  intro i j k l
  rcases lt_trichotomy (factor Q k * a p i) (factor Q l * a p j) with lt|he|gt
  · rw [eq] at lt
    have hl := ((continuous_const (y := factor Q k)).mul (cb i)).continuousAt.eventually_lt
      ((continuous_const (y := factor Q l)).mul (cb j)).continuousAt (x₀ := p) lt
    exact hl.mono fun _ h _ ↦ h.le
  · exact Eventually.of_forall (ties _ _ _ _ he)
  have hl := ((continuous_const (y := factor Q l)).mul (ca j)).continuousAt.eventually_lt
    ((continuous_const (y := factor Q k)).mul (ca i)).continuousAt (x₀ := p) gt
  exact hl.mono fun _ h e ↦ (h.not_gt e).elim

def tile (H : Set J) (x y : J → ℝ) (s t : ℝ) (i : J) :=
  along x y (if i ∈ H then s else t) i

variable (H : Set J) {x y : J → ℝ}

theorem tile_cont (x y : J → ℝ) {u v : ℝ × ℝ → ℝ} (cu : Continuous u)
    (cv : Continuous v) (i : J) : Continuous (fun z ↦ tile H x y (u z) (v z) i) := by
  have ct : Continuous (fun z ↦ if i ∈ H then u z else v z) := by
    by_cases e : i ∈ H <;> simp [e,cu,cv]
  exact ((continuous_const.sub ct).mul continuous_const).add (ct.mul continuous_const)

theorem tile_between {s t : ℝ} (hs : s ∈ unitRange) (ht : t ∈ unitRange)
    (i : J) : min (x i) (y i) ≤ tile H x y s t i ∧ tile H x y s t i ≤ max (x i) (y i) := by
  let a := if i ∈ H then s else t
  have ha : a ∈ unitRange := by unfold a; split <;> assumption
  rcases ha.1.eq_or_lt with e|lt
  · change _ ≤ along x y a i ∧ along x y a i ≤ _
    simp [← e,along]
  rcases ha.2.eq_or_lt with e|gt
  · change _ ≤ along x y a i ∧ along x y a i ≤ _
    simp [e,along]
  exact along_between lt gt _

theorem tile_pos (hx : pos x) (hy : pos y) {s t : ℝ} (hs : s ∈ unitRange)
    (ht : t ∈ unitRange) : pos (tile H x y s t) :=
  fun i ↦ (lt_min (hx i) (hy i)).trans_le (tile_between H hs ht i).1

theorem tile_add (x y : J → ℝ) (a b c d : ℝ) :
    tile H x y a c + tile H x y b d = tile H x y a d + tile H x y b c := by
  funext i
  by_cases e : i ∈ H <;> simp [tile,e,add_comm]

theorem tile_corner (x y : J → ℝ) (s t : ℝ) (z : ℝ × ℝ) (i : J) :
    tile H x y (min s z.1) (min t z.2) i = tile H x y s t i ∨
      tile H x y (max s z.1) (max t z.2) i = tile H x y s t i := by
  by_cases e : i ∈ H
  · rcases le_total s z.1 with l|l
    · left; simp [tile,e,min_eq_left l]
    right; simp [tile,e,max_eq_left l]
  rcases le_total t z.2 with l|l
  · left; simp [tile,e,min_eq_left l]
  right; simp [tile,e,max_eq_left l]

theorem tile_mono (le : x ≤ y) {s t a b : ℝ} (hs : s ≤ a) (ht : t ≤ b) :
    tile H x y s t ≤ tile H x y a b := by
  intro i
  have hl : (if i ∈ H then s else t) ≤ (if i ∈ H then a else b) := by split <;> assumption
  unfold tile along
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (le i))]

theorem regular_corner [Fintype J] (hq : 0 < Q) (D : ℕ) (le : x ≤ y) (s t : ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s,t), Compatible Q D
      (tile H x y (min s z.1) (min t z.2)) (tile H x y (max s z.1) (max t z.2)) := by
  refine close_comparisons (fun z ↦ tile H x y (min s z.1) (min t z.2))
    (fun z ↦ tile H x y (max s z.1) (max t z.2)) (s,t)
    (tile_cont H x y (continuous_const.min continuous_fst) (continuous_const.min continuous_snd))
    (tile_cont H x y (continuous_const.max continuous_fst) (continuous_const.max continuous_snd))
    (by simp) ?_
  intro i j k l e z hz
  simp only [min_self] at e
  have hleft := mul_le_mul_of_nonneg_left
    (tile_mono H le (min_le_left s z.1) (min_le_left t z.2) j) (zpow_pos hq l.val).le
  have hright := mul_le_mul_of_nonneg_left
    (tile_mono H le (le_max_left s z.1) (le_max_left t z.2) j) (zpow_pos hq l.val).le
  rcases tile_corner H x y s t z i with hi|hi
  · rw [hi,e] at hz
    exact (hz.not_ge hleft).elim
  rw [hi,e]
  exact hright

end DegreeInvariants.Grid
