module

public import DegreeInvariants.ActionRecovery

/-!
# Odd multiplicities and a second rate

On round t starting at zero, use the freshly computed presentation
2t+1 times. This does not require any additional pivot operations.
After m rounds there are m² presentations in the empirical mixture.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Three Restriction Real Finset

def copies (t : ℕ) := 2*t + 1

theorem copies_pos (t : ℕ) : 0 < (copies t : ℝ) :=
  Nat.cast_pos.mpr (Nat.zero_lt_succ _)

theorem copies_sum (m : ℕ) : ∑ t ∈ range m, copies t = m^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,copies]; ring

theorem copies_sum_real (m : ℕ) : (∑ t ∈ range m, (copies t : ℝ)) = (m:ℝ)^2 := by
  exact_mod_cast copies_sum m

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
  {g : Integral O} {V : Matrix I J O} {u d : J → ℝ}

/-- Every individual column charge is dominated by the current pivot sum. -/
theorem dominates (V : Matrix I J O) (g : Integral O) (hd : ∀ i, 0 < d i)
    (r : I) (j : J) : g.val (V r j) / d j ≤ cost g V d := by
  obtain ⟨U,h⟩ := eliminate g V hd
  obtain ⟨B,hB⟩ := h.back
  have hn : 0 ≤ cost g V d := by
    rw [← h.total]
    exact sum_nonneg fun i _ ↦ div_nonneg (g.nonneg _) (hd _).le
  rw [div_le_iff₀ (hd _)]
  conv => lhs; rw [← hB,Matrix.mul_apply]
  refine g.sum_bound _ _ (mul_nonneg hn (hd _).le) ?_
  intro i _
  refine (g.mul_le _ _).trans ((h.bound i j).trans ?_)
  rw [← h.total]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (f := fun a ↦ g.val (U a a) / d a)
      (fun a _ ↦ div_nonneg (g.nonneg _) (hd a).le) (mem_univ i)) (hd j).le

def budget (u : J → ℝ) (t : ℕ) (i : J) := (copies t : ℝ) * u i
def ask (u : J → ℝ) (A : ℕ → J → ℝ) (t : ℕ) := price (budget u t) (A t)

structure Weighted (g : Integral O) (V : Matrix I J O) (u : J → ℝ)
    (A : ℕ → J → ℝ) (U : ℕ → Matrix J J O) : Prop where
  start : A 0 = 0
  advance : ∀ t i, A (t+1) i = A t i + copies t * rowCost g (U t) i
  pivot : ∀ t, Presentation g V (ask u A t) (U t)

theorem weighted_exists (hu : Caps g V u) : ∃ A U, Weighted g V u A U := by
  let X := {a : J → ℝ // ∀ i, 0 ≤ a i}
  have hb (t : ℕ) (i) : 0 < budget u t i := mul_pos (copies_pos _) (hu.pos _)
  choose U hU using fun (t : ℕ) (x : X) ↦ eliminate g V (price_positive (hb t) x.property)
  let update (t : ℕ) (x : X) : X :=
    ⟨fun i ↦ x.val i + copies t * rowCost g (U t x) i,fun i ↦ add_nonneg (x.property i)
      (mul_nonneg (copies_pos _).le (hu.bounds (hU t x).toFlag i).1)⟩
  let x : ℕ → X := Nat.rec ⟨0,fun _ ↦ le_rfl⟩ update
  exact ⟨fun n ↦ (x n).val,fun n ↦ U n (x n),rfl,fun n i ↦ rfl,fun n ↦ hU n (x n)⟩

namespace Weighted
variable {A : ℕ → J → ℝ} {U : ℕ → Matrix J J O} (h : Weighted g V u A U)
include h

theorem mono (i : J) : Monotone (fun t ↦ A t i) := by
  apply monotone_nat_of_le_succ
  intro t
  change A t i ≤ A (t+1) i
  rw [h.advance]
  exact le_add_of_nonneg_right (mul_nonneg (copies_pos _).le (g.nonneg _))

theorem nn (t : ℕ) (i : J) : 0 ≤ A t i := by
  simpa [h.start] using h.mono i (Nat.zero_le t)

theorem positive (hu : Caps g V u) (t : ℕ) (i : J) : 0 < ask u A t i :=
  price_positive (fun j ↦ mul_pos (copies_pos _) (hu.pos j)) (h.nn t) i

theorem ask_mono (hu : Caps g V u) (i : J) : Monotone (fun t ↦ ask u A t i) := by
  intro s t hst
  have hh : (copies s : ℝ) ≤ copies t := Nat.cast_le.mpr (by unfold copies; omega)
  exact add_le_add (sqrt_le_sqrt (h.mono i hst))
    (sqrt_le_sqrt (add_le_add (h.mono i hst) (mul_le_mul_of_nonneg_right hh (hu.pos i).le)))

theorem gain (hu : Caps g V u) (t : ℕ) :
    copies t * cost g V (ask u A t) ≤ roots (A (t+1)) - roots (A t) := by
  rw [← (h.pivot t).total,Finset.mul_sum,roots,roots,← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_div_assoc,h.advance]
  exact secant (h.nn t i) (mul_nonneg (copies_pos _).le (g.nonneg _))
    (mul_le_mul_of_nonneg_left (hu.bounds (h.pivot t).toFlag i).2 (copies_pos _).le)
    (mul_pos (copies_pos _) (hu.pos _))

/-- The cost of each column at today's prices is at most the
cumulative weighted average of the previous pivot costs. -/
theorem per_column (hu : Caps g V u) (tight : ∀ i, ∃ a, u i = g.val (V a i))
    (t : ℕ) (i : J) :
    ((t:ℝ)+1)^2 * (u i / ask u A t i) ≤ roots (A (t+1)) := by
  obtain ⟨r,hr⟩ := tight i
  have hs (s : ℕ) (hst : s ∈ range (t+1)) :
      (copies s : ℝ) * (u i / ask u A t i) ≤ roots (A (s+1)) - roots (A s) := by
    have hl := h.ask_mono hu i (Nat.le_of_lt_succ (mem_range.mp hst))
    apply le_trans _ (h.gain hu s)
    apply mul_le_mul_of_nonneg_left _ (copies_pos _).le
    apply (div_le_div_of_nonneg_left (hu.pos i).le (h.positive hu s i) hl).trans
    exact (congrArg (fun y ↦ y / ask u A s i) hr).le.trans (dominates V g (h.positive hu s) r i)
  have hh := sum_le_sum hs
  rw [← Finset.sum_mul,copies_sum_real, Nat.cast_add,Nat.cast_one,
    sum_range_sub (fun a ↦ roots (A a)),h.start] at hh
  simpa [roots] using hh

end Weighted
end DegreeInvariants.Diagonal
