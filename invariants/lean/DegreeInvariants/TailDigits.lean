module

public import DegreeInvariants.TropicalTails

/-!
# A probability attached to the minor formula

The rational number below uses the increments of the logarithmic
tail index. No rank, Smith factor, stopping rule or probability
distribution is supplied to the construction.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.RandomModulus
open Finset Restriction

variable {q : ℕ} {J : Type*} {w v : Finset J → ℝ}

def height (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) (h : ℕ) : ℕ :=
  Classical.choose (index_pow hq hw S h)

theorem index_eq_pow (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) (h : ℕ) :
    index q w S h = (q:ℝ)^height hq hw S h :=
  Classical.choose_spec (index_pow hq hw S h)

theorem pow_strict (hq : 2 ≤ q) : StrictMono fun i : ℕ ↦ (q:ℝ)^i :=
  fun _ _ h ↦ pow_lt_pow_right₀ (by exact_mod_cast (show 1 < q by omega)) h

theorem height_zero (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) :
    height hq hw S 0 = 0 := by
  apply (pow_strict hq).injective
  exact (index_eq_pow hq hw S 0).symm.trans
    ((index_zero hw.toValid q S).trans (pow_zero _).symm)

theorem height_mono (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) :
    Monotone (height hq hw S) := by
  intro i j h
  apply (pow_strict hq).le_iff_le.mp
  exact (index_eq_pow hq hw S i).symm.trans_le
    ((index_mono hq hw.toValid S h).trans_eq (index_eq_pow hq hw S j))

def digits (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) (i : ℕ) : ℕ :=
  height hq hw S (i+1) - height hq hw S i

theorem heights_sum (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) (h : ℕ) :
    height hq hw S h = ∑ i ∈ range h, digits hq hw S i := by
  induction h with
  | zero => simp [height_zero]
  | succ h ih =>
    rw [sum_range_succ,← ih,digits,Nat.add_sub_of_le (height_mono hq hw S (Nat.le_succ h))]

theorem eventual (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) :
    ∃ B n, TopSet w S B ∧ ∀ h : ℕ, n ≤ h → digits hq hw S h = B.card := by
  obtain ⟨B,n,hb,H⟩ := final_index hq hw S
  refine ⟨B,n,hb,fun h hh ↦ ?_⟩
  have hp : height hq hw S (h+1) = height hq hw S h + B.card := by
    apply (pow_strict hq).injective
    change (q:ℝ)^height hq hw S (h+1) = (q:ℝ)^(height hq hw S h+B.card)
    rw [pow_add,← index_eq_pow,← index_eq_pow,H _ hh,H _ (Nat.le_succ_of_le hh),
      Nat.succ_mul,pow_add,mul_assoc]
  rw [digits,hp,Nat.add_sub_cancel_left]

theorem has_cutoff (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) :
    ∃ n, Stable (digits hq hw S) n := by
  obtain ⟨_,n,_,hn⟩ := eventual hq hw S
  exact ⟨n,fun j hj ↦ (hn j hj).trans (hn n le_rfl).symm⟩

def cutoff (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) :=
  Classical.choose (has_cutoff hq hw S)

theorem stable (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) :
    Stable (digits hq hw S) (cutoff hq hw S) :=
  Classical.choose_spec (has_cutoff hq hw S)

def reading (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) : ℚ :=
  prob q (digits hq hw S) (cutoff hq hw S)

/-- The prime-to-q part of the denominator is exactly 1+q+...+q^r. -/
theorem denominator (hq : 2 ≤ q) (hw : Discrete q w) {S B : Finset J}
    (hb : TopSet w S B) (r : ℕ) :
    PrimeToDen q (reading hq hw S) (rep q r) ↔ B.card = r := by
  obtain ⟨C,n,hc,H⟩ := eventual hq hw S
  have he := le_antisymm (hc.2.2 B hb.1 hb.2.1) (hb.2.2 C hc.1 hc.2.1)
  rw [reading,denominator_iff hq,← stable hq hw S (n + cutoff hq hw S) (Nat.le_add_left _ _),
    H _ (Nat.le_add_right _ _),he]

theorem reading_iff_index (hq : 2 ≤ q) (hw : Discrete q w) (hv : Discrete q v)
    (S : Finset J) :
    reading hq hw S = reading hq hv S ↔ ∀ h, index q w S h = index q v S h := by
  rw [reading,reading,probability_iff hq (stable hq hw S) (stable hq hv S)]
  constructor
  · intro e h
    rw [index_eq_pow hq hw,index_eq_pow hq hv,heights_sum,heights_sum,e]
  intro h
  have he (i : ℕ) : height hq hw S i = height hq hv S i :=
    (pow_strict hq).injective ((index_eq_pow hq hw S i).symm.trans
       ((h i).trans (index_eq_pow hq hv S i)))
  funext i
  rw [digits,digits,he,he]

end DegreeInvariants.RandomModulus
