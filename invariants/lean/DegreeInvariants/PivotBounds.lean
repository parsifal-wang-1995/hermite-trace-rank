module

public import DegreeInvariants.PivotIteration
public import DegreeInvariants.TriangularPowers

/-!
# Finite upper and lower certificates at the midpoint

The mean trial cost above and the diagonal extraction below use
exactly the same sequence of ordinary eliminations. The certified
width does not require an optimizer or a separation assumption.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Three Restriction Real Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I]
  [Fintype J] [DecidableEq J]
variable {g : Integral O} {t₀ : O} {V : Matrix I J O} {u : J → ℝ}
  {A : ℕ → J → ℝ} {U : ℕ → Matrix J J O}

omit [Nonempty I] in
/-- Extract a single, possibly different, entry from every column. -/
theorem Laws.column_bound (p : Laws g t₀) (V : Matrix I J O) (f : J → I) :
    roots (fun j ↦ g.val (V (f j) j)) ^ 2 ≤ p.val (copy V) * Fintype.card J := by
  classical
  let W (z : J) := Matrix.of (fun i j ↦ if i = z then V (f z) j else 0)
  have hf (z : J) : Flag V (W z) := by
    constructor
    · refine ⟨Matrix.of fun i j ↦ if i = z ∧ j = f z then 1 else 0,?_⟩
      ext i j
      rw [Matrix.mul_apply,Fintype.sum_eq_single (f z)]
      · simp [W]
      intro k hk
      simp [hk]
    refine ⟨fun i ↦ if i = z then 0 else 1,?_⟩
    intro i j hij
    have hi : i = z := by
      by_contra hn
      exact hij (by simp [W,hn])
    subst i
    by_cases e : j = z
    · exact .inl e.symm
    exact .inr (by simp [e])
  have h : ∀ j, (∑ z, g.val (W z j j)) = g.val (V (f j) j) := by
    intro j
    rw [Fintype.sum_eq_single j]
    · simp [W]
    intro z hz
    simp [W,Ne.symm hz,g.zero]
  simpa only [h,roots] using p.lower V W hf

def spending (g : Integral O) (V : Matrix I J O) (u : J → ℝ)
    (A : ℕ → J → ℝ) (m : ℕ) :=
  ∑ t ∈ range m, charge u (A t) * cost g V (price u (A t))

namespace Run
variable (h : Run g V u A U)
include h

theorem extraction (p : Laws g t₀) (m : ℕ) :
    roots (A m)^2 ≤ p.val (copy V) * m := by
  have e := p.lower V (fun t : Fin m ↦ U t.val) (fun t ↦ (h.pivot t.val).toFlag)
  have he (j) : (∑ t : Fin m, g.val (U t.val j j)) = A m j :=
    (Fin.sum_univ_eq_sum_range (fun t ↦ rowCost g (U t) j) m).trans (h.accumulated m j).symm
  simpa only [he,roots,Fintype.card_fin] using e

theorem below [Nonempty J] (hu : Caps g V u) (m : ℕ) {y : ℝ}
    (hy : ∀ d ∈ simplex (univ : Finset J), y ≤ cost g V d) :
    y * m ≤ spending g V u A m := by
  have eq : y * m = ∑ _t ∈ range m, y := by simp [mul_comm]
  rw [eq]
  refine sum_le_sum ?_
  intro t _
  have pos := price_positive hu.pos (h.nonnegative t)
  let C := charge u (A t)
  have hc : 0 < C := sum_pos (fun i _ ↦ pos i) univ_nonempty
  have hp : (fun i ↦ C⁻¹ * price u (A t) i) ∈ simplex univ := by
    refine ⟨fun i _ ↦ mul_pos (inv_pos.mpr hc) (pos i),?_⟩
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hc.ne'
  have hlow := hy _ hp
  rw [cost,scaled_trial _ _ _ (inv_pos.mpr hc),div_inv_eq_mul,mul_comm] at hlow
  exact hlow

theorem finite_bounds [Nonempty J] (hu : Caps g V u) (p : Laws g t₀) (m : ℕ) :
    roots (A m)^2 ≤ p.val (copy V) * m ∧
    p.val (copy V) * m ≤ spending g V u A m ∧
    spending g V u A m ≤ roots (A m)^2 + roots u * roots (A m) :=
  ⟨h.extraction p m,h.below hu m (fun _ hd ↦ p.upper V hd),h.total hu m⟩

theorem upper_total (hu : Caps g V u) (p : Laws g t₀) (m : ℕ) :
    spending g V u A m ≤ p.val (copy V) * m +
      (roots u * √(p.val (copy V))) * √(m : ℝ) := by
  have he := h.extraction p m
  have hl := le_sqrt_of_sq_le he
  rw [Real.sqrt_mul (p.nonneg _)] at hl
  rw [mul_assoc (roots u)]
  exact (h.total hu m).trans (add_le_add he (mul_le_mul_of_nonneg_left hl (roots_pos _)))

/-- The upper bound minus the lower bound, in Z units. -/
theorem width [Nonempty J] (hu : Caps g V u) (p : Laws g t₀) {m : ℕ} (hm : 0 < m) :
    let L := roots (A m) / √(m : ℝ)
    let H := √(spending g V u A m / m)
    L ≤ √(p.val (copy V)) ∧ √(p.val (copy V)) ≤ H ∧ H - L ≤ roots u / (2 * √(m : ℝ)) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ps := sqrt_pos_of_pos hm'
  obtain ⟨he,hb,ht⟩ := h.finite_bounds hu p m
  have hl := le_sqrt_of_sq_le he
  rw [Real.sqrt_mul (p.nonneg _)] at hl
  refine ⟨(div_le_iff₀ ps).mpr hl,sqrt_le_sqrt ((le_div_iff₀ hm').mpr hb),?_⟩
  have hu' := roots_pos u
  have ha := roots_pos (A m)
  rw [sub_le_iff_le_add,show roots u / (2 * √(m:ℝ)) = roots u / 2 / √(m:ℝ) by rw [div_div],
    ← add_div,sqrt_le_left (by positivity),div_pow,sq_sqrt hm'.le]
  exact div_le_div_of_nonneg_right (ht.trans (by nlinarith [sq_nonneg (roots u)])) hm'.le

/-- The largest entry of each nonzero column gives a relative error
bound, independent of how small these entries are. -/
theorem relative_width [Nonempty J] (hu : Caps g V u) (p : Laws g t₀) {m : ℕ}
    (hm : 0 < m) (tight : ∀ j, ∃ i, u j = g.val (V i j)) :
    √(spending g V u A m / m) - roots (A m) / √(m : ℝ) ≤
    √(p.val (copy V)) * √(Fintype.card J : ℝ) / (2 * √(m : ℝ)) := by
  choose f hf using tight
  have hcap := le_sqrt_of_sq_le (p.column_bound V f)
  rw [Real.sqrt_mul (p.nonneg _),← show u = _ from funext hf] at hcap
  exact (h.width hu p hm).2.2.trans (div_le_div_of_nonneg_right hcap (by positivity))

end Run
end DegreeInvariants.Diagonal
