module

public import DegreeInvariants.ResidualOrders
public import DegreeInvariants.PriceCells

/-!
# Common elimination when no shifted comparisons reverse

The range of shifts is exactly the given determinant increment bound.
A pivot legal at the sum of two prices is then legal at each price.
Thus one gets additivity across the segment without assuming convexity.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Restriction Finset

abbrev Steps (D : ℕ) := ↥(Icc (-(D:ℤ)) (0:ℤ))

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I]
  [DecidableEq J] {g : Integral O} {V : Matrix I J O}
  {Q : ℝ} {x y : J → ℝ} {D : ℕ}

def factor (Q : ℝ) {D : ℕ} (k : Steps D) := Q^k.val

def Compatible (Q : ℝ) (D : ℕ) (x y : J → ℝ) : Prop :=
  ∀ i j (k l : Steps D),
    factor Q k * x i < factor Q l * x j → factor Q k * y i ≤ factor Q l * y j

omit [DecidableEq J] in
theorem Compatible.symm (h : Compatible Q D x y) : Compatible Q D y x :=
  fun i j k l e ↦ le_of_not_gt fun f ↦ e.not_ge (h j i l k f)

theorem column_step (depth : Depth g V (Q^D)) (hg : discrete g Q) (hq : 1 < Q)
    {i : I} {j : J} (hpos : 0 < g.val (V i j)) (hmax : ∀ a, g.val (V a j) ≤ g.val (V i j)) :
    ∃ k : Steps D, g.val (V i j) = factor Q k := by
  obtain ⟨b,e⟩ := hg _ (fun h ↦ hpos.ne' ((congrArg _ h).trans g.zero))
  obtain ⟨a,ha,hh⟩ := singleton_max g V j
  have eq := ha.trans (le_antisymm (hmax a) (hh i))
  have upper : b ≤ 0 := (zpow_le_zpow_iff_right₀ hq).mp
    (by rw [zpow_zero,← e]; exact g.le_one _)
  have low := depth ∅ j (show 0 < weight _ V {j} from hpos.trans_eq eq.symm)
  rw [weight_empty,insert_empty_eq,eq] at low
  have hp := pow_pos (zero_lt_one.trans hq) D
  have bound : -(D:ℤ) ≤ b := by
    rw [← zpow_le_zpow_iff_right₀ hq,zpow_neg,zpow_natCast,← e,inv_le_iff_one_le_mul₀ hp,mul_comm]
    exact low
  exact ⟨⟨b,mem_Icc.mpr ⟨bound,upper⟩⟩,e⟩

theorem same_pivot (depth : Depth g V (Q^D)) (hg : discrete g Q) (hq : 1 < Q)
    (hx : pos x) (hy : pos y) (cmp : Compatible Q D x y)
    {i : I} {j : J} (hp : 0 < g.val (V i j))
    (best : ∀ a b, g.val (V a b) * (x b + y b) ≤ g.val (V i j) * (x j + y j))
    (a : I) (b : J) : g.val (V a b) * x b ≤ g.val (V i j) * x j := by
  have hmax (l) := (mul_le_mul_iff_left₀ (add_pos (hx j) (hy j))).mp (best l j)
  obtain ⟨k,hk⟩ := column_step depth hg hq hp hmax
  obtain ⟨r,_,hr⟩ := singleton_max g V b
  refine (mul_le_mul_of_nonneg_right (hr a) (hx b).le).trans ?_
  by_contra! h
  have hp' := pos_of_mul_pos_left ((mul_pos hp (hx j)).trans h) (hx b).le
  obtain ⟨l,hl⟩ := column_step depth hg hq hp' hr
  have hy' : g.val (V i j) * y j ≤ g.val (V r b) * y b := by
    rw [hk,hl] at h ⊢
    exact cmp _ _ _ _ h
  have z := best r b
  rw [mul_add,mul_add] at z
  exact z.not_gt (add_lt_add_of_lt_of_le h hy')

variable [Fintype J]

theorem compatible_add (depth : Depth g V (Q^D)) (hg : discrete g Q) (hq : 1 < Q)
    (hx : pos x) (hy : pos y) (cmp : Compatible Q D x y) :
    quoteMass g V (x+y) = quoteMass g V x + quoteMass g V y := by
  classical
  suffices ∀ (s : Finset J) (W : Matrix I J O), active W = s → Depth g W (Q^D) →
      quoteMass g W (x+y) = quoteMass g W x + quoteMass g W y from this _ V rfl depth
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro W wall deep
    by_cases zero : ∀ i j, W i j = 0
    · simp [quoteMass,cost_zero _ _ zero]
    have pos' (j) := add_pos (hx j) (hy j)
    obtain ⟨T,i,j,c,r,p,lt⟩ := choose_step g W (fun j ↦ inv_pos.mpr (pos' j)) zero
    rw [wall] at lt
    have hi : 0 < g.val (W i j) :=
      p.pivot.trans_gt (mul_pos p.pos (inv_pos.mpr (pos' j)))
    have he : g.val (W i j) * (x j+y j) = r := by
      rw [p.pivot,mul_assoc,inv_mul_cancel₀ (pos' j).ne',mul_one]
    have best (a b) : g.val (W a b) * (x b+y b) ≤ g.val (W i j) * (x j+y j) := by
      rw [he]
      exact (le_div_iff₀ (pos' b)).mp (by simpa only [div_eq_mul_inv] using p.bound a b)
    have best' (a b) : g.val (W a b) * (y b+x b) ≤ g.val (W i j) * (y j+x j) := by
      simpa only [add_comm] using best a b
    have pivot (z : J → ℝ) (hz : pos z) (h : ∀ a b,
        g.val (W a b) * z b ≤ g.val (W i j) * z j) :
        quoteMass g W z = g.val (W i j)*z j + quoteMass g T z := by
      have st : Step g W T (fun b ↦ (z b)⁻¹) i j c (g.val (W i j)*z j) := by
        refine ⟨(fun b ↦ inv_pos.mpr (hz b)),mul_pos hi (hz j),?_,?_,p.rem,p.clear⟩
        · rw [mul_assoc,mul_inv_cancel₀ (hz j).ne',mul_one]
        intro a b
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ (hz b)).mpr (h a b)
      exact st.cost_eq
    rw [pivot (x+y) pos' best,pivot x hx (same_pivot deep hg hq hx hy cmp hi best),
      pivot y hy (same_pivot deep hg hq hy hx cmp.symm hi best'),
      ih _ lt T rfl (deep.residual p),Pi.add_apply]
    ring

end DegreeInvariants.Grid
