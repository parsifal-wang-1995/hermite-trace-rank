module

public import DegreeInvariants.PivotUpper

/-!
# Attainment of all one-step identities

Adjoin the pivot column and row to any maximizing residual minor.
Zero columns and zero final levels cost zero throughout.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Restriction Matrix Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
variable {g : Integral O} {V R : Matrix I J O} {d : J → ℝ}
  {i₀ : I} {j₀ : J} {c : I → O} {μ : ℝ}

omit [Fintype J] in
theorem missing {A : Finset J} {j : J} (hj : j ∈ A) (h : ∀ i, V i j = 0) :
    weight g.toGauge V A = 0 := by
  apply le_antisymm _ (weight_nonneg _ _ _)
  refine sup'_le _ _ ?_
  intro f _
  unfold minorValue
  rw [det_eq_zero_of_column_eq_zero ⟨j,hj⟩ (fun i ↦ h (f i)),g.zero]

theorem cost_zero (g : Integral O) (V : Matrix I J O) (h : ∀ i j, V i j = 0)
    (d : J → ℝ) : cost g V d = 0 := by
  unfold cost trial partialSum
  refine sum_eq_zero ?_
  intro k hk
  obtain ⟨A,hA,he⟩ := level_attained (weight g.toGauge V) d (S := univ) (mem_range.mp hk)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by rw [(mem_powersetCard.mp hA).2]; omega)
  rw [he,missing hj (fun i ↦ h i j),zero_mul,zero_div]

namespace Step
variable (p : Step g V R d i₀ j₀ c μ)
include p

omit [Fintype J] in
theorem adjoining {A : Finset J} (ha : j₀ ∉ A) :
    g.val (V i₀ j₀) * weight g.toGauge R A ≤ weight g.toGauge V (insert j₀ A) := by
  classical
  obtain ⟨f,_,he⟩ := exists_mem_eq_sup' univ_nonempty (minorValue g.toGauge R A)
  let cols : Unit ⊕ ↥A → ↥(insert j₀ A) :=
    Sum.elim (fun _ ↦ ⟨j₀,mem_insert_self _ _⟩)
      (fun j ↦ ⟨j.val,mem_insert_of_mem j.property⟩)
  have hc : Function.Bijective cols := by
    refine (Fintype.bijective_iff_injective_and_card cols).mpr ⟨?_,?_⟩
    · rintro (x|x) (y|y) eq
      · simp
      · have h : j₀ = y.val := congrArg Subtype.val eq
        exact (ha (h.symm ▸ y.property)).elim
      · have h : x.val = j₀ := congrArg Subtype.val eq
        exact (ha (h ▸ x.property)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : ↥(insert j₀ A) ↦ z.val) eq))
    simp [card_insert_of_notMem ha,add_comm]
  let e := Equiv.ofBijective cols hc
  let rows := Sum.elim (fun _ : Unit ↦ i₀) f
  let M := V.submatrix rows (fun j ↦ (e j).val)
  let U := Matrix.of (fun _ _ : Unit ↦ V i₀ j₀)
  let W := Matrix.of (fun (_ : Unit) (j : ↥A) ↦ V i₀ j.val)
  let H := R.submatrix f (fun j : ↥A ↦ j.val)
  have hx : M.det = (fromBlocks U W 0 H).det := by
    apply det_eq_of_forall_row_eq_smul_add_const
      (Sum.elim (fun _ : Unit ↦ (0:O)) (fun i ↦ c (f i))) (.inl ()) rfl
    rintro (x|x) (y|y)
    · change V i₀ j₀ = V i₀ j₀ + 0 * V i₀ j₀
      ring
    · change V i₀ y.val = V i₀ y.val + 0 * V i₀ y.val
      ring
    · change V (f x) j₀ = 0 + c (f x) * V i₀ j₀
      rw [zero_add,← sub_eq_zero,← p.rem,p.clear]
    · change V (f x) y.val = R (f x) y.val + c (f x) * V i₀ y.val
      rw [p.rem,sub_add_cancel]
  rw [det_fromBlocks_zero₂₁,det_unique U] at hx
  refine le_trans ?_ (minor_bound g.toGauge V rows e)
  rw [weight,he]
  change g.val (V i₀ j₀) * g.val H.det ≤ g.val M.det
  rw [hx,g.mul]
  exact le_rfl

theorem recurrence {k : ℕ} (hk : k < Fintype.card J) :
    mass g V d (k+1) = μ * mass g R d k := by
  refine le_antisymm (p.upper hk) ?_
  obtain ⟨A,hA,he⟩ := level_attained (weight g.toGauge R) d (S := univ)
    (show k ≤ (univ : Finset J).card by simpa using hk.le)
  unfold mass
  rw [he]
  by_cases h : j₀ ∈ A
  · rw [missing h p.clear,zero_mul,mul_zero]
    exact mass_nonneg g V p.positive hk
  have hin : insert j₀ A ∈ (univ : Finset J).powersetCard (k+1) :=
    mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem h,(mem_powersetCard.mp hA).2]⟩
  refine le_trans ?_ (level_le_of_mem hin)
  rw [sdiff_insert]
  have hj : j₀ ∈ univ \ A := by simp [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.adjoining h)
    (prod_pos fun j _ ↦ p.positive j).le)
  rw [p.pivot,← prod_erase_mul _ d hj]
  ring_nf
  exact le_rfl

theorem cost_eq : cost g V d = μ + cost g R d := by
  let n := Fintype.card J - 1
  have hn : Fintype.card J = n+1 := (Nat.sub_add_cancel
    (Fintype.card_pos_iff.mpr ⟨j₀⟩)).symm
  have end0 : mass g R d (n+1) = 0 := by
    rw [mass,← hn,← card_univ,level_top,missing (mem_univ j₀) p.clear]
  have init (A : Matrix I J O) : mass g A d 0 = ∏ j, d j :=
    level_zero (weight_valid _ _) _ _
  have start : mass g V d 1 / mass g V d 0 = μ := by
    rw [p.recurrence (show 0 < Fintype.card J by omega),init,init,
      mul_div_cancel_right₀ _ (prod_pos fun j _ ↦ p.positive j).ne']
  change (∑ k ∈ range (univ : Finset J).card, mass g V d (k+1) / mass g V d k) =
    μ + ∑ k ∈ range (univ : Finset J).card, mass g R d (k+1) / mass g R d k
  rw [card_univ,hn,sum_range_succ',start,sum_range_succ _ n,end0,zero_div,add_zero,add_comm]
  congr 1
  refine sum_congr rfl ?_
  intro k hk
  have hh := mem_range.mp hk
  rw [p.recurrence (show k+1 < Fintype.card J by omega),
      p.recurrence (show k < Fintype.card J by omega),mul_div_mul_left _ _ p.pos.ne']

end Step
end DegreeInvariants.Diagonal
