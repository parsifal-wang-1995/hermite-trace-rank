module

public import DegreeInvariants.PivotLower
public import DegreeInvariants.PriceGrid

/-!
# A bound on single-column determinant increments survives elimination

The largest allowed ratio is R. A zero determinant does not
impose a condition. The residual matrix has a zero pivot column,
so all its nonzero prescribed minors omit that column.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Restriction Matrix Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [DecidableEq J]
  {g : Integral O} {V W : Matrix I J O} {d : J → ℝ}
  {i : I} {j : J} {c : I → O} {μ R : ℝ}

/-- A cap R for the loss when a labelled minor is extended by one column. -/
def Depth (g : Integral O) (V : Matrix I J O) (R : ℝ) :=
  ∀ A : Finset J, ∀ j, 0 < weight g.toGauge V (insert j A) →
    weight g.toGauge V A ≤ R * weight g.toGauge V (insert j A)

theorem adjunction (p : Step g V W d i j c μ) {A : Finset J} (hj : j ∉ A) :
    weight g.toGauge V (insert j A) = g.val (V i j) * weight g.toGauge W A := by
  classical
  refine le_antisymm (sup'_le _ _ ?_) (p.adjoining hj)
  intro f _
  let S := insert j A
  let n := A.card
  have hn : S.card = n+1 := card_insert_of_notMem hj
  let e : Fin (n+1) ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hn)).symm
  let b := e.symm ⟨j,mem_insert_self _ _⟩
  have eb : (e b).val = j := congrArg Subtype.val (e.apply_symm_apply _)
  let q : Fin n → ↥A := fun l ↦ ⟨(e (b.succAbove l)).val, by
    rcases mem_insert.mp (e (b.succAbove l)).property with h|h
    · exact (b.succAbove_ne l (e.injective (Subtype.ext (h.trans eb.symm)))).elim
    exact h⟩
  have hq : Function.Bijective q := by
    exact (Fintype.bijective_iff_injective_and_card q).mpr
      ⟨fun x y h ↦ Fin.succAbove_right_injective (p := b)
        (e.injective (Subtype.ext (congrArg (fun a : ↥A ↦ a.val) h))),by simp [n]⟩
  let q' := Equiv.ofBijective q hq
  let M := W.submatrix (f ∘ e) (fun k ↦ (e k).val)
  let u := fun k ↦ V i (e k).val
  have h0 (k) : M k b = 0 := by simp only [M,submatrix_apply,eb,p.clear]
  have hn0 := mul_nonneg (g.nonneg (V i j)) (weight_nonneg g.toGauge W A)
  unfold minorValue
  rw [← det_submatrix_equiv_self e,submatrix_submatrix]
  have split : V.submatrix (f ∘ e) ((fun k : ↥S ↦ k.val) ∘ e) =
      Matrix.of fun l k ↦ M l k + c (f (e l)) * u k := by
    ext l k
    simp only [M,u,submatrix_apply,Function.comp_apply,Matrix.of_apply,p.rem,sub_add_cancel]
  rw [split]
  apply g.det_bound
  · rw [det_eq_zero_of_column_eq_zero b h0,g.zero]; exact hn0
  intro a
  rw [det_succ_column _ b]
  refine g.sum_bound _ _ hn0 ?_
  intro l _
  by_cases hl : l = a
  · subst l
    have hm : (M.updateRow a u).submatrix a.succAbove b.succAbove =
        W.submatrix (f ∘ e ∘ a.succAbove) (fun k ↦ (q' k).val) := by
      ext x y
      rw [submatrix_apply,updateRow_ne (a.succAbove_ne _)]
      rfl
    rw [hm,updateRow_self,mul_assoc]
    apply le_trans (g.mul_le _ _)
    rw [g.mul,show u b = V i j from congrArg (V i) eb]
    exact mul_le_mul_of_nonneg_left (minor_bound g.toGauge W (f ∘ e ∘ a.succAbove) q')
      (g.nonneg _)
  rw [updateRow_ne hl,h0,mul_zero,zero_mul,g.zero]
  exact hn0

theorem Depth.residual (depth : Depth g V R) (p : Step g V W d i j c μ) :
    Depth g W R := by
  intro A b h
  have hj : j ∉ insert b A := fun hj ↦ h.ne' (missing hj p.clear)
  have hj' : j ∉ A := fun he ↦ hj (mem_insert_of_mem he)
  have hp : 0 < g.val (V i j) := p.pivot.trans_gt (mul_pos p.pos (p.positive j))
  have hi : 0 < weight g.toGauge V (insert b (insert j A)) := by
    rw [insert_comm,adjunction p hj]
    exact mul_pos hp h
  have hh := depth _ _ hi
  rw [adjunction p hj',insert_comm b j,adjunction p hj,mul_left_comm] at hh
  exact (mul_le_mul_iff_right₀ hp).mp hh

theorem singleton_max (g : Integral O) (V : Matrix I J O) (j : J) :
    ∃ i, weight g.toGauge V {j} = g.val (V i j) ∧ ∀ l, g.val (V l j) ≤ g.val (V i j) := by
  classical
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun l ↦ g.val (V l j)) univ_nonempty
  refine ⟨i,?_,fun l ↦ hi l (mem_univ _)⟩
  let x : ↥({j} : Finset J) := ⟨j,mem_singleton_self _⟩
  let : Unique ↥({j} : Finset J) := ⟨⟨x⟩,fun z ↦ Subtype.ext (mem_singleton.mp z.property)⟩
  have h (f : ↥({j} : Finset J) → I) : minorValue g.toGauge V {j} f = g.val (V (f x) j) := by
    rw [minorValue,det_unique]
    rfl
  refine le_antisymm (sup'_le _ _ fun f _ ↦ (h f).le.trans (hi _ (mem_univ _))) ?_
  exact (h (fun _ ↦ i)).symm.le.trans
    (le_sup' (minorValue g.toGauge V {j}) (mem_univ _))

end DegreeInvariants.Grid
