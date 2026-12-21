module

public import DegreeInvariants.GridTies
public import DegreeInvariants.PriceCells

/-!
# A minimizer on all the integer levels

The matrix term below is the determinant expression on the
actual input. The continuous input is a supporting vector satisfying
the coordinate conditions at the constrained minimizer.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J]
  [DecidableEq J] {g : Integral O} {V : Matrix I J O}
  {Q : ℝ} {K : ℤ} {u v A : J → ℝ}

def mesh (Q : ℝ) (k : J → ℤ) (i : J) : ℝ := Q^(k i)
def allowed (K : ℤ) (k : J → ℤ) : Prop := ∀ i, k i ∈ Icc (-K) K
def problem (M : (J → ℝ) → ℝ) (A y : J → ℝ) := M y + ∑ i, A i / y i

/-- The linear support and the independent coordinate conditions.
A supporting vector with these properties comes from the convex
first-order condition in the paper. -/
structure Support (Q : ℝ) (K : ℤ) (M : (J → ℝ) → ℝ) (A u : J → ℝ) : Prop where
  witness : ∃ c : J → ℝ,
    (∀ y, pos y → (∑ i, c i * y i) ≤ M y) ∧
    (∑ i, c i * u i) = M u ∧
    ∀ i, Balance Q K (u i) (c i) (A i)

structure LeastLevel (K : ℤ) (P : (J → ℤ) → ℝ) (k : J → ℤ) : Prop where
  valid : allowed K k
  best : ∀ l, allowed K l → P k ≤ P l
  least : ∀ l, allowed K l → P l ≤ P k → k ≤ l

omit [Fintype J] [DecidableEq J] in
theorem LeastLevel.unique {P : (J → ℤ) → ℝ} {k l} (h : LeastLevel K P k)
    (h' : LeastLevel K P l) : k = l :=
  le_antisymm (h.least _ h'.valid (h'.best _ h.valid))
    (h'.least _ h.valid (h.best _ h'.valid))

omit [Fintype J] [DecidableEq J] in
theorem mesh_pos (hq : 1 < Q) (k : J → ℤ) : pos (mesh Q k) :=
  fun _ ↦ zpow_pos (zero_lt_one.trans hq) _

omit [Fintype J] [DecidableEq J] in
theorem rounded_agrees {k : J → ℤ} (hq : 1 < Q)
    (hr : ∀ i, Rounds Q (Real.sqrt Q) (u i) (k i)) : agrees Q u (mesh Q k) :=
  fun i j _ _ he ↦ (midpoint_scale hq).shifted (hr i) (hr j) he

theorem rounded_optimum (hg : discrete g Q) (hq : 1 < Q)
    (inside : ∀ i, Q^(-K) ≤ u i ∧ u i ≤ Q^K)
    (supp : Support Q K (quoteMass g V) A u) :
    ∃ k, LeastLevel K (fun l ↦ problem (quoteMass g V) A (mesh Q l)) k ∧
      ∀ i, 1 ≤ k i ↔ Real.sqrt Q < u i := by
  have s := midpoint_scale hq
  have hu : pos u := fun i ↦ (zpow_pos s.positive _).trans_le (inside i).1
  choose k hk hr using fun i ↦ s.locate (inside i)
  obtain ⟨c,hc,e,bal⟩ := supp.witness
  have exactK := exact_on_cell hg V hu (mesh_pos hq k) (rounded_agrees hq hr) c hc e
  let f (l : J → ℤ) (i : J) := term (c i) (A i) (mesh Q l i)
  let P (l : J → ℤ) := problem (quoteMass g V) A (mesh Q l)
  have tight : (∑ i, f k i) = P k := by
    simp only [f,term,sum_add_distrib,exactK,P,problem]
  have lower (l) : (∑ i, f l i) ≤ P l := by
    unfold P problem f term
    rw [sum_add_distrib]
    exact add_le_add (hc _ (mesh_pos hq l)) le_rfl
  have least (l : J → ℤ) (hl : allowed K l) (i : J) :
      f k i ≤ f l i ∧ (f l i ≤ f k i → k i ≤ l i) := (bal i).least s (hr i) (hl i)
  refine ⟨k,⟨hk,?_,?_⟩,fun i ↦ s.threshold (hr i)⟩
  · intro l hl
    exact tight.symm.le.trans ((sum_le_sum fun i _ ↦ (least l hl i).1).trans (lower _))
  intro l hl he i
  have eq : (∑ i, f k i) = ∑ i, f l i :=
    le_antisymm (sum_le_sum fun i _ ↦ (least l hl i).1)
      ((lower l).trans (he.trans_eq tight.symm))
  exact (least l hl i).2 (((sum_eq_sum_iff_of_le (fun j _ ↦ (least l hl j).1)).mp
    eq i (mem_univ i)).symm.le)

def radius (J : Type) [Fintype J] (D : ℕ) : ℤ := ↑(D*Fintype.card J+1)

omit [DecidableEq J] in
theorem margins (J : Type) [Fintype J] (hq : 1 < Q) (D : ℕ) :
    Q^(-radius J D) * (Q^D)^Fintype.card J < Real.sqrt Q ∧
      Real.sqrt Q * (Q^D)^Fintype.card J < Q^(radius J D) := by
  have s := midpoint_scale hq
  have e : Q ^ radius J D = (Q^D)^Fintype.card J * Q := by
    rw [radius,zpow_natCast,pow_succ,pow_mul]
  have h₀ := pow_pos (pow_pos s.positive D) (Fintype.card J)
  rw [zpow_neg,e]
  constructor
  · refine lt_trans ?_ s.one
    rw [inv_mul_lt_iff₀ (mul_pos h₀ s.positive),mul_one]
    exact lt_mul_of_one_lt_right h₀ hq
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left s.top h₀

/-- A central threshold inferred from the two continuous problems.
The assumptions spell out which inputs from convex geometry are used.
The finite grid, clipping and tie-preserving rounding are conclusions. -/
theorem central_test (hg : discrete g Q) (hq : 1 < Q) {D : ℕ}
    (geom : Geometry (problem (quoteMass g V) A) (Q^D))
    (minima : Minima (problem (quoteMass g V) A) (Q^(-radius J D)) (Q^(radius J D)) v u)
    (supp : Support Q (radius J D) (quoteMass g V) A u)
    {α : ℝ} {x : J → ℝ} (hx : ∀ i, 0 < x i)
    (target : ∀ i, x i * (v i)^2 = α * Q) :
    ∃ k, LeastLevel (radius J D) (fun l ↦ problem (quoteMass g V) A (mesh Q l)) k ∧
      ∀ i, 1 ≤ k i ↔ x i < α := by
  obtain ⟨k,hk,he⟩ := rounded_optimum hg hq minima.inside supp
  obtain ⟨hl,hr⟩ := margins J hq D
  refine ⟨k,hk,fun i ↦ ?_⟩
  rw [he,geom.threshold minima hl hr,← sq_lt_sq₀ (Real.sqrt_nonneg _) (minima.positive i).le,
    Real.sq_sqrt (zero_lt_one.trans hq).le,← mul_lt_mul_iff_right₀ (hx i),target i,
    mul_lt_mul_iff_left₀ (zero_lt_one.trans hq)]

end DegreeInvariants.Grid
