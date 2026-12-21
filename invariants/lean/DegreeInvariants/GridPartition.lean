module

public import DegreeInvariants.CentralReading
public import Mathlib.Data.Pi.Interval

/-!
# Termination and the central formula

The splitting rule produces a terminal chord crossing each chosen
coordinate. The slope is selected using just the finite data of the
family. The last theorem needs no precomputed partition or prior
knowledge of the threshold that the chord will return.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Finset

variable {J : Type} [Fintype J] [DecidableEq J] {K : ℤ}

namespace Family
variable (f : Family J) {x y : J → ℤ}

def terminal (K : ℤ) (i : J) (d : ℝ) : Prop :=
  ∃ (k l : J → ℤ) (a b : ℝ), f.Best K a k ∧ f.Best K b l ∧ k < l ∧
    (∀ w, k ≤ w → w ≤ l → f.eval (f.slope k l) k ≤ f.eval (f.slope k l) w) ∧
    k i < 1 ∧ 1 ≤ l i ∧ d = f.slope k l

theorem reach (i : J) {a b : ℝ} (hx : f.Best K a x) (hy : f.Best K b y)
    (lt : x < y) (lo : x i < 1) (hi : 1 ≤ y i) :
    ∃ d, f.terminal K i d := by
  suffices ∀ (s : Finset (J → ℤ)) (x y : J → ℤ) (a b : ℝ),
      Icc x y = s → f.Best K a x → f.Best K b y → x < y → x i < 1 → 1 ≤ y i →
        ∃ d, f.terminal K i d from this _ x y a b rfl hx hy lt lo hi
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro l r c e hs hc he hlt hl hr
    let t := f.slope l r
    obtain ⟨z,hz,hm⟩ := exists_min_image (Icc l r) (f.eval t)
      ⟨l,mem_Icc.mpr ⟨le_rfl,hlt.le⟩⟩
    obtain ⟨hzl,hzr⟩ := mem_Icc.mp hz
    have opt : ∀ w, l ≤ w → w ≤ r → f.eval t z ≤ f.eval t w :=
      fun w h1 h2 ↦ hm w (mem_Icc.mpr ⟨h1,h2⟩)
    rcases (opt l le_rfl hlt.le).eq_or_lt with eq|strict
    · exact ⟨t,l,r,c,e,hc,he,hlt,fun w h1 h2 ↦ eq.symm.le.trans (opt w h1 h2),hl,hr,rfl⟩
    have valid : allowed K z := fun j ↦ mem_Icc.mpr
      ⟨(mem_Icc.mp (hc.valid j)).1.trans (hzl j),(hzr j).trans (mem_Icc.mp (he.valid j)).2⟩
    have hz' := f.split hc he hlt valid opt
    rcases lt_or_ge (z i) 1 with left|right
    · have ne : l ≠ z := fun e' ↦ strict.ne (congrArg (f.eval t) e'.symm)
      have sub : Icc z r ⊂ s := hs ▸ Icc_ssubset_Icc_left hlt.le
        (hzl.lt_of_ne ne) le_rfl
      exact ih _ sub z r t e rfl hz' he
        (hzr.lt_of_ne fun h ↦ left.not_ge (h.symm ▸ hr)) left hr
    have ne : z ≠ r := fun e' ↦ strict.ne
      ((congrArg (f.eval t) e').trans (f.slope_tie hlt).symm)
    have sub : Icc l z ⊂ s := hs ▸ Icc_ssubset_Icc_right hlt.le le_rfl (hzr.lt_of_ne ne)
    exact ih _ sub l z c t rfl hc hz'
      (hzl.lt_of_ne fun h ↦ hl.not_ge (h.symm ▸ right)) hl right

theorem crossing (hK : 0 < K) (i : J) : ∃ d, f.terminal K i d := by
  let l : J → ℤ := fun _ ↦ -K
  let r : J → ℤ := fun _ ↦ K
  have le : l ≤ r := fun _ ↦ by dsimp [l,r]; omega
  have lt : l < r := le.lt_of_ne fun h ↦ by
    have hi : -K = K := congrFun h i
    omega
  have between (x : J → ℤ) (hx : allowed K x) : l ≤ x ∧ x ≤ r :=
    ⟨fun j ↦ (mem_Icc.mp (hx j)).1,fun j ↦ (mem_Icc.mp (hx j)).2⟩
  obtain ⟨v,_,hv⟩ := exists_min_image (Icc l r) (f.slope l)
    ⟨l,mem_Icc.mpr ⟨le_rfl,le⟩⟩
  obtain ⟨w,_,hw⟩ := exists_max_image (Icc l r) (fun x ↦ f.slope x r)
    ⟨r,mem_Icc.mpr ⟨le,le_rfl⟩⟩
  have hl : f.Best K (f.slope l v) l := by
    refine ⟨fun j ↦ mem_Icc.mpr ⟨le_rfl,le j⟩,?_⟩
    intro x hx
    rcases (between x hx).1.eq_or_lt with e|e
    · rw [e]
    have h := hv x (mem_Icc.mpr (between x hx))
    have h' := (le_div_iff₀ (sub_pos.mpr (f.strict e))).mp h
    unfold eval
    linarith
  have hr : f.Best K (f.slope w r) r := by
    refine ⟨fun j ↦ mem_Icc.mpr ⟨le j,le_rfl⟩,?_⟩
    intro x hx
    rcases (between x hx).2.eq_or_lt with e|e
    · rw [e]
    have h := hw x (mem_Icc.mpr (between x hx))
    have h' := (div_le_iff₀ (sub_pos.mpr (f.strict e))).mp h
    unfold eval
    linarith
  exact f.reach i hl hr lt (by simp only [l]; omega) (by simp only [r]; omega)

def density (hK : 0 < K) (i : J) := Classical.choose (f.crossing hK i)

theorem density_spec (hK : 0 < K) (i : J) :
    f.terminal K i (f.density hK i) := Classical.choose_spec (f.crossing hK i)

end Family

variable {O I : Type} [CommRing O] [Fintype I] [Nonempty I] {g : Integral O}
  {V : Matrix I J O} {Q : ℝ} {m y : J → ℝ} {D : ℕ}

omit [DecidableEq J] in
theorem radius_pos (J : Type) [Fintype J] (D : ℕ) : 0 < radius J D := by
  unfold radius
  positivity

theorem Data.per_copy (d : Data g V Q D m y) (i : J) :
    d.family.density (radius_pos J D) i = (y i)⁻¹ ^ 2 := by
  obtain ⟨k,l,a,b,hk,hl,hlt,none,hi,hi',e⟩ := d.family.density_spec (radius_pos J D) i
  exact e.trans (d.central hk hl hlt none hi hi')

theorem central_formula [Nonempty J] {z : O}
    (d : Data g V Q D (fun _ ↦ 1) y) (p : Laws g z) :
    Real.sqrt (p.val (Three.copy V)) =
      ∑ i, Real.sqrt (d.family.density (radius_pos J D) i) :=
  principal_value d p _ (fun i ↦ d.family.density_spec _ i)

end DegreeInvariants.Grid
