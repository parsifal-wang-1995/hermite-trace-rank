module

public import DegreeInvariants.OddPrices

/-!
# A certified interval with relative width at most n/m

The gap proof uses a price bound from all previous rounds. An
m-round run needs m eliminations. Its m² formal copies enter the
proof of the lower certificate only.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Three Restriction Real Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
  {g : Integral O} {z : O} {V : Matrix I J O} {u : J → ℝ}

def totalCost (g : Integral O) (V : Matrix I J O) (u : J → ℝ) (A : ℕ → J → ℝ) (m : ℕ) :=
  ∑ t ∈ range m, copies t * cost g V (ask u A t) * ∑ i, ask u A t i

theorem Laws.free [Nonempty J] (p : Laws g z) (V : Matrix I J O)
    {d : J → ℝ} (hd : ∀ i, 0 < d i) :
    p.val (copy V) ≤ cost g V d * ∑ i, d i := by
  have hc : 0 < ∑ i, d i := sum_pos (fun i _ ↦ hd i) univ_nonempty
  have h : (fun i ↦ (∑ j, d j)⁻¹ * d i) ∈ simplex univ := by
    refine ⟨fun i _ ↦ mul_pos (inv_pos.mpr hc) (hd i),?_⟩
    rw [← Finset.mul_sum,inv_mul_cancel₀ hc.ne']
  have he := p.upper V h
  rw [cost,scaled_trial _ _ _ (inv_pos.mpr hc),div_inv_eq_mul] at he
  exact he

namespace Weighted
variable {A : ℕ → J → ℝ} {U : ℕ → Matrix J J O} (h : Weighted g V u A U)
include h

theorem accumulated (m : ℕ) (i : J) :
    A m i = ∑ t ∈ range m, copies t * rowCost g (U t) i := by
  induction m with
  | zero => simp [h.start]
  | succ m ih => rw [h.advance,ih,sum_range_succ]

theorem lower (p : Laws g z) (m : ℕ) : roots (A m) ≤ √(p.val (copy V)) * m := by
  let K := Σ t : Fin m, Fin (copies t.val)
  have ht : Fintype.card K = m^2 := by
    simp only [K,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_eq_sum_range,copies_sum]
  have hc (j : J) : (∑ a : K, g.val (U a.1.val j j)) = A m j := by
    rw [h.accumulated,← Fin.sum_univ_eq_sum_range]
    simp only [K,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,rowCost]
  have he := p.lower V (fun a : K ↦ U a.1.val) (fun a ↦ (h.pivot _).toFlag)
  simp only [hc,ht,Nat.cast_pow] at he
  have hi := le_sqrt_of_sq_le he
  rw [sqrt_mul (p.nonneg _),sqrt_sq (Nat.cast_nonneg _)] at hi
  exact hi

/-- Uniform control of the difference between the two square roots. -/
theorem increment (hu : Caps g V u) (tight : ∀ i, ∃ a, u i = g.val (V a i))
    (p : Laws g z) (t : ℕ) (i : J) :
    √(A t i + budget u t i) - √(A t i) ≤ 2 * √(p.val (copy V)) := by
  have hb : 0 ≤ A t i + budget u t i :=
    add_nonneg (h.nn _ _) (mul_pos (copies_pos _) (hu.pos _)).le
  have eq : √(A t i + budget u t i) - √(A t i) =
      copies t * (u i / ask u A t i) := by
    rw [← mul_div_assoc,eq_div_iff (h.positive hu t i).ne']
    change _ * (√(A t i) + √(A t i + budget u t i)) = budget u t i
    nlinarith only [sq_sqrt hb,sq_sqrt (h.nn t i)]
  rw [eq]
  have col := (h.per_column hu tight t i).trans (h.lower p (t+1))
  rw [Nat.cast_succ] at col
  have hn : 0 < (t:ℝ)+1 := by positivity
  have le : (copies t : ℝ) ≤ 2 * ((t : ℝ) + 1) := by
    unfold copies
    push_cast
    linarith
  have small := (mul_le_mul_iff_right₀ hn).mp
    (show ((t:ℝ)+1) * (((t:ℝ)+1) * (u i / ask u A t i)) ≤
      ((t:ℝ)+1) * √(p.val (copy V)) by rw [← mul_assoc,← sq,mul_comm _ (√_)]; exact col)
  exact (mul_le_mul_of_nonneg_right le (div_pos (hu.pos i) (h.positive hu _ _)).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left small (by norm_num))

theorem bill_bound (hu : Caps g V u) (tight : ∀ i, ∃ a, u i = g.val (V a i))
    (p : Laws g z) (t : ℕ) :
    (∑ i, ask u A t i) ≤ 2 * roots (A t) + 2 * Fintype.card J * √(p.val (copy V)) := by
  calc
    _ ≤ ∑ i, (2 * √(A t i) + 2 * √(p.val (copy V))) := by
      refine sum_le_sum fun i _ ↦ ?_
      unfold ask price
      linarith only [h.increment hu tight p t i]
    _ = _ := by
      rw [sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,roots]
      ring

theorem upper (hu : Caps g V u) (tight : ∀ i, ∃ a, u i = g.val (V a i))
    (p : Laws g z) (m : ℕ) :
    totalCost g V u A m ≤ roots (A m)^2 + 2 * Fintype.card J * √(p.val (copy V)) * roots (A m) := by
  induction m with
  | zero => simp [totalCost,h.start,roots]
  | succ m ih =>
    have hn : 0 ≤ ∑ i, ask u A m i :=
      sum_nonneg fun i _ ↦ (h.positive hu _ _).le
    have inc : 0 ≤ roots (A (m+1)) - roots (A m) := by
      refine sub_nonneg.mpr (sum_le_sum fun i _ ↦ sqrt_le_sqrt ?_)
      exact h.mono i (Nat.le_succ m)
    have he := mul_le_mul (h.gain hu m) (h.bill_bound hu tight p m) hn inc
    rw [totalCost,sum_range_succ]
    refine (add_le_add ih he).trans ?_
    nlinarith only [sq_nonneg (roots (A (m+1)) - roots (A m))]

theorem above [Nonempty J] (hu : Caps g V u) (p : Laws g z) (m : ℕ) :
    p.val (copy V) * (m:ℝ)^2 ≤ totalCost g V u A m := by
  rw [mul_comm,← copies_sum_real,Finset.sum_mul]
  refine sum_le_sum fun t _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (p.free V (h.positive hu t)) (copies_pos _).le

theorem interval [Nonempty J] (hu : Caps g V u) (tight : ∀ i, ∃ a, u i = g.val (V a i))
    (p : Laws g z) {m : ℕ} (hm : 0 < m) :
    let Z := √(p.val (copy V))
    let L := roots (A m) / m
    let H := √(totalCost g V u A m) / m
    L ≤ Z ∧ Z ≤ H ∧ H - L ≤ Fintype.card J * Z / m := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨(div_le_iff₀ hp).mpr (h.lower p m),(le_div_iff₀ hp).mpr ?_,?_⟩
  · apply le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (p.nonneg _)]
    exact h.above hu p m
  rw [← sub_div]
  refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr ?_) hp.le
  have hr := roots_pos (A m)
  rw [sqrt_le_left (by positivity)]
  exact (h.upper hu tight p m).trans (by
    nlinarith only [sq_nonneg ((Fintype.card J : ℝ) * √(p.val (copy V)))])

end Weighted
end DegreeInvariants.Diagonal
