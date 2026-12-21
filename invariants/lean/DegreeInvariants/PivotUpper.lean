module

public import DegreeInvariants.IntegralGauge

/-!
# A pivot of greatest norm divided by its column price

Elimination uses just integral row operations. Expanding a minor
along one row costs at most the pivot, including when that minor
does not use the pivot column.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Restriction Matrix Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]

def mass (g : Integral O) (V : Matrix I J O) (d : J → ℝ) (k : ℕ) :=
  level (weight g.toGauge V) univ d k

def cost (g : Integral O) (V : Matrix I J O) (d : J → ℝ) :=
  trial (weight g.toGauge V) univ d

structure Step (g : Integral O) (V R : Matrix I J O) (d : J → ℝ)
    (i₀ : I) (j₀ : J) (c : I → O) (μ : ℝ) : Prop where
  positive : ∀ j, 0 < d j
  pos : 0 < μ
  pivot : g.val (V i₀ j₀) = μ * d j₀
  bound : ∀ i j, g.val (V i j) ≤ μ * d j
  rem : ∀ i j, R i j = V i j - c i * V i₀ j
  clear : ∀ i, R i j₀ = 0

variable {g : Integral O} {V R : Matrix I J O} {d : J → ℝ}
  {i₀ : I} {j₀ : J} {c : I → O} {μ : ℝ}

theorem mass_nonneg (g : Integral O) (V : Matrix I J O) (hd : ∀ j, 0 < d j)
    {k : ℕ} (hk : k ≤ Fintype.card J) : 0 ≤ mass g V d k := by
  obtain ⟨A,_,hA⟩ := level_attained (weight g.toGauge V) d (S := univ)
    (show k ≤ univ.card by simpa)
  rw [mass,hA]
  exact mul_nonneg (weight_nonneg _ _ _) (prod_pos fun j _ ↦ hd j).le

namespace Step
variable (p : Step g V R d i₀ j₀ c μ)

include p

omit [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J] in
theorem rem_bound (i : I) (j : J) : g.val (R i j) ≤ μ * d j := by
  rw [p.rem]
  exact (g.sub_le _ _).trans (max_le (p.bound _ _) ((g.mul_le _ _).trans (p.bound _ _)))

theorem expand {k : ℕ} {A : Finset J} (hk : A.card = k+1)
    (e : Fin (k+1) ≃ ↥A) (f : Fin (k+1) → I)
    (M : Matrix (Fin (k+1)) (Fin (k+1)) O) (a : Fin (k+1))
    (ha : ∀ j, g.val (M a j) ≤ μ * d (e j).val)
    (hrest : ∀ i, i ≠ a → ∀ j, M i j = R (f i) (e j).val) :
    g.val M.det ≤ μ * mass g R d k / (∏ j ∈ univ \ A, d j) := by
  have hb := prod_pos (s := univ \ A) (f := d) fun j _ ↦ p.positive j
  have hk' : k ≤ Fintype.card J := by
    have := card_le_univ A
    omega
  rw [det_succ_row M a]
  refine g.sum_bound _ _ (div_nonneg
    (mul_nonneg p.pos.le (mass_nonneg g R p.positive hk')) hb.le) ?_
  intro j _
  let t := (e j).val
  have ht : t ∈ A := (e j).property
  let B := A.erase t
  have hB : B.card = k := by simp [B,card_erase_of_mem ht,hk]
  let b : Fin k → ↥B := fun l ↦ ⟨(e (j.succAbove l)).val, mem_erase.mpr ⟨by
    intro h
    exact j.succAbove_ne l (e.injective (Subtype.ext h)),(e _).property⟩⟩
  have hbij : Function.Bijective b := by
    apply (Fintype.bijective_iff_injective_and_card b).mpr
    exact ⟨fun l l' h ↦ Fin.succAbove_right_injective (p := j)
      (e.injective (Subtype.ext (congrArg (fun y : ↥B ↦ y.val) h))),by simp [hB]⟩
  let b' := Equiv.ofBijective b hbij
  have rest : M.submatrix a.succAbove j.succAbove =
      R.submatrix (f ∘ a.succAbove) (fun l ↦ (b' l).val) := by
    ext l q
    exact hrest _ (a.succAbove_ne l) _
  have hl : weight g.toGauge R B * (∏ x ∈ univ \ B, d x) ≤ mass g R d k :=
    level_le_of_mem (mem_powersetCard.mpr ⟨subset_univ _,hB⟩)
  have hb' : t ∉ univ \ A := by simp [ht]
  rw [show univ \ B = insert t (univ \ A) from sdiff_erase (mem_univ t),prod_insert hb'] at hl
  rw [mul_assoc,rest]
  refine le_trans (g.mul_le _ _) ((le_div_iff₀ hb).mpr ?_)
  rw [g.mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (ha j)
    (minor_bound g.toGauge R (f ∘ a.succAbove) b') (g.nonneg _) (mul_pos p.pos
      (p.positive _)).le) hb.le).trans ?_
  change μ * d t * weight g.toGauge R B * _ ≤ _
  calc
    _ = μ * (weight g.toGauge R B * (d t * (∏ x ∈ univ \ A, d x))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl p.pos.le

theorem upper {k : ℕ} (hk : k < Fintype.card J) :
    mass g V d (k+1) ≤ μ * mass g R d k := by
  classical
  obtain ⟨A,hA,he⟩ := level_attained (weight g.toGauge V) d (S := univ)
    (show k+1 ≤ (univ : Finset J).card by simpa)
  have hA' := (mem_powersetCard.mp hA).2
  let e : Fin (k+1) ≃ ↥A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hA')).symm
  rw [mass,he]
  refine (le_div_iff₀ (prod_pos fun j _ ↦ p.positive j)).mp (sup'_le _ _ ?_)
  intro f _
  unfold minorValue
  rw [← det_submatrix_equiv_self e,submatrix_submatrix]
  let M := R.submatrix (f ∘ e) (fun j ↦ (e j).val)
  let u := fun j ↦ V i₀ (e j).val
  have split : V.submatrix (f ∘ e) ((fun j : ↥A ↦ j.val) ∘ e) =
      Matrix.of fun i j ↦ M i j + c (f (e i)) * u j := by
    ext i j
    simp only [submatrix_apply,Function.comp_apply,Matrix.of_apply,M,u,p.rem,sub_add_cancel]
  rw [split]
  refine g.det_bound M u (fun i ↦ c (f (e i))) ?_ ?_
  · exact p.expand hA' e (f ∘ e) M 0 (fun _ ↦ p.rem_bound _ _) (by intros; rfl)
  intro i
  apply p.expand hA' e (f ∘ e) _ i
  · intro j
    rw [updateRow_self]
    exact p.bound _ _
  intro l hl j
  rw [updateRow_ne hl]
  rfl

end Step
end DegreeInvariants.Diagonal
