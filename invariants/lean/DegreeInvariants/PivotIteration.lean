module

public import DegreeInvariants.PriceElimination

/-!
# A finite averaging argument in place of an entropy duality theorem

For each column, accumulate its diagonal weights in x. With an
upper bound u for one new weight, the next unnormalized price
is √x + √(x+u). A secant inequality bounds the total cost
on every prefix. The argument works with zero attained weights.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Restriction Real Finset

variable {J : Type} [Fintype J]

def roots (a : J → ℝ) := ∑ i, √(a i)
def price (u a : J → ℝ) (i : J) := √(a i) + √(a i + u i)
def charge (u a : J → ℝ) := ∑ i, price u a i
def objective (u a : J → ℝ) := roots a ^ 2 + roots u * roots a
def bill (d c : J → ℝ) := (∑ i, d i) * ∑ i, c i / d i

theorem roots_pos (a : J → ℝ) : 0 ≤ roots a :=
  sum_nonneg fun _ _ ↦ sqrt_nonneg _

omit [Fintype J] in
theorem price_positive {u a : J → ℝ} (hu : ∀ i, 0 < u i) (ha : ∀ i, 0 ≤ a i) (j : J) :
    0 < price u a j :=
  add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sqrt_pos_of_pos (add_pos_of_nonneg_of_pos
    (ha j) (hu j)))

theorem secant {a c u : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hcu : c ≤ u) (hu : 0 < u) :
    c / (√a + √(a+u)) ≤ √(a+c) - √a := by
  have hpos := add_pos_of_nonneg_of_pos (sqrt_nonneg a)
    (sqrt_pos_of_pos (add_pos_of_nonneg_of_pos ha hu))
  rw [div_le_iff₀ hpos]
  have up := sub_nonneg.mpr (sqrt_le_sqrt (le_add_of_nonneg_right (a := a) hc))
  calc
    _ = (√(a+c) - √a) * (√a + √(a+c)) := by
      nlinarith only [sq_sqrt ha, sq_sqrt (add_nonneg ha hc)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (sqrt_le_sqrt (add_le_add le_rfl hcu))) up

theorem price_bound {u a : J → ℝ} (hu : ∀ i, 0 < u i) (ha : ∀ i, 0 ≤ a i) :
    charge u a ≤ 2 * roots a + roots u := by
  unfold charge roots
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have h : √(a i + u i) ≤ √(a i) + √(u i) := by
    rw [sqrt_le_left (by positivity)]
    nlinarith only [sq_sqrt (ha i), sq_sqrt (hu i).le,
      mul_nonneg (sqrt_nonneg (a i)) (sqrt_nonneg (u i))]
  unfold price
  linarith

theorem step_bound {u a c : J → ℝ} (hu : ∀ i, 0 < u i) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ u i) :
    bill (price u a) c ≤ objective u (a+c) - objective u a := by
  have h : (∑ i, c i / price u a i) ≤ roots (a+c) - roots a := by
    unfold roots
    rw [← sum_sub_distrib]
    exact sum_le_sum fun i _ ↦ secant (ha i) (hc i).1 (hc i).2 (hu i)
  have hn := sum_nonneg (s := univ) (f := fun i ↦ c i / price u a i)
    fun i _ ↦ div_nonneg (hc i).1 (price_positive hu ha i).le
  calc
    _ ≤ (2*roots a + roots u) * (roots (a+c) - roots a) :=
      mul_le_mul (price_bound hu ha) h hn (by have := roots_pos a; have := roots_pos u; positivity)
    _ ≤ _ := by
      unfold objective
      nlinarith only [sq_nonneg (roots (a+c) - roots a)]

variable {O I : Type} [CommRing O] [Fintype I] [Nonempty I] [DecidableEq J]

def rowCost (g : Integral O) (U : Matrix J J O) (i : J) := g.val (U i i)

/-- Positive column caps, allowed to be loose at zero columns. -/
structure Caps (g : Integral O) (V : Matrix I J O) (u : J → ℝ) : Prop where
  pos : ∀ i, 0 < u i
  upper : ∀ i j, g.val (V i j) ≤ u j

variable {g : Integral O} {V : Matrix I J O} {u : J → ℝ}

omit [Fintype J] [Nonempty I] [DecidableEq J] in
theorem Caps.bounds (hu : Caps g V u) {U : Matrix J J O} (h : Flag V U) (j : J) :
    0 ≤ rowCost g U j ∧ rowCost g U j ≤ u j := by
  obtain ⟨L,rfl⟩ := h.rows
  refine ⟨g.nonneg _,?_⟩
  rw [rowCost,Matrix.mul_apply]
  exact g.sum_bound _ _ (hu.pos j).le (fun i _ ↦ (g.mul_le _ _).trans (hu.upper i j))

structure Run (g : Integral O) (V : Matrix I J O) (u : J → ℝ)
    (A : ℕ → J → ℝ) (U : ℕ → Matrix J J O) : Prop where
  start : A 0 = 0
  advance : ∀ n, A (n+1) = A n + rowCost g (U n)
  pivot : ∀ n, Presentation g V (price u (A n)) (U n)

theorem exists_run (hu : Caps g V u) : ∃ A U, Run g V u A U := by
  let X := {a : J → ℝ // ∀ i, 0 ≤ a i}
  choose U hU using fun x : X ↦ eliminate g V (price_positive hu.pos x.property)
  let update (x : X) : X :=
    ⟨x.val + rowCost g (U x),fun i ↦ add_nonneg (x.property i)
      (hu.bounds (hU x).toFlag i).1⟩
  let x : ℕ → X := Nat.rec ⟨0,fun _ ↦ le_rfl⟩ (fun _ y ↦ update y)
  exact ⟨fun n ↦ (x n).val,fun n ↦ U (x n),rfl,fun n ↦ rfl,fun n ↦ hU (x n)⟩

variable {A : ℕ → J → ℝ} {U : ℕ → Matrix J J O}
namespace Run
variable (h : Run g V u A U)
include h

theorem accumulated (n : ℕ) (i : J) :
    A n i = ∑ t ∈ range n, rowCost g (U t) i := by
  induction n with
  | zero => simp [h.start]
  | succ n ih => rw [h.advance,Pi.add_apply,ih,sum_range_succ]

theorem nonnegative (n : ℕ) (i : J) : 0 ≤ A n i := by
  rw [h.accumulated]
  exact sum_nonneg fun _ _ ↦ g.nonneg _

theorem total (hu : Caps g V u) (m : ℕ) :
    (∑ t ∈ range m, charge u (A t) * cost g V (price u (A t))) ≤ objective u (A m) := by
  induction m with
  | zero => simp [objective,roots,h.start]
  | succ m ih =>
    rw [sum_range_succ,h.advance,← (h.pivot m).total]
    have hs := step_bound hu.pos (h.nonnegative m) (hu.bounds (h.pivot m).toFlag)
    exact (add_le_add ih hs).trans_eq (add_sub_cancel _ _)

end Run
end DegreeInvariants.Diagonal
