module

public import DegreeInvariants.PivotLower

/-!
# A triangular presentation at any positive real column prices

The same presentation both exposes the diagonal for a lower
restriction and factors the original matrix for the upper bound.
No extension containing elements of the specified prices is used.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Restriction Matrix Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]

/-- Upper triangular support in some order, allowing equal heights. -/
structure Flag (V : Matrix I J O) (U : Matrix J J O) : Prop where
  rows : ∃ L : Matrix J I O, L * V = U
  height : ∃ h : J → ℕ, ∀ i j, U i j ≠ 0 → i = j ∨ h i < h j

structure Presentation (g : Integral O) (V : Matrix I J O) (d : J → ℝ)
    (U : Matrix J J O) : Prop extends Flag V U where
  back : ∃ A : Matrix I J O, A * U = V
  bound : ∀ i j, g.val (U i j) ≤ g.val (U i i) / d i * d j
  total : (∑ i, g.val (U i i) / d i) = cost g V d

variable {g : Integral O} {V R : Matrix I J O} {d : J → ℝ}
  {i₀ : I} {j₀ : J} {c : I → O} {μ : ℝ} {U : Matrix J J O}

theorem Step.extend (p : Step g V R d i₀ j₀ c μ) (h : Presentation g R d U) :
    Presentation g V d (U.updateRow j₀ (V i₀)) := by
  classical
  obtain ⟨L,hl⟩ := h.rows
  obtain ⟨A,ha⟩ := h.back
  obtain ⟨z,hz⟩ := h.height
  have hcol (i : J) : U i j₀ = 0 := by
    rw [← hl,Matrix.mul_apply]
    simp [p.clear]
  have hrow (j : J) : U j₀ j = 0 := by
    apply g.eq_zero.mp
    exact le_antisymm (by simpa [hcol,g.zero] using h.bound j₀ j) (g.nonneg _)
  have hp : g.val (V i₀ j₀) / d j₀ = μ := by
    rw [p.pivot,mul_div_cancel_right₀ _ (p.positive _).ne']
  constructor
  · constructor
    · let E : Matrix I I O := 1 - vecMulVec c ((1 : Matrix I I O) i₀)
      have hunit : ((1 : Matrix I I O) i₀ ᵥ* V) = V i₀ := by
        ext j
        change ((1 : Matrix I I O) * V) i₀ j = _
        rw [Matrix.one_mul]
      have he : E * V = R := by
        unfold E
        rw [Matrix.sub_mul,Matrix.one_mul,vecMulVec_mul,hunit]
        ext i j
        exact (p.rem i j).symm
      refine ⟨(L*E).updateRow j₀ ((1 : Matrix I I O) i₀),?_⟩
      rw [updateRow_mul,Matrix.mul_assoc,he,hl,hunit]
    refine ⟨fun i ↦ if i = j₀ then 0 else z i + 1,?_⟩
    intro i j hij
    by_cases hi : i = j₀
    · subst i
      by_cases hj : j = j₀
      · exact .inl hj.symm
      exact .inr (by simp [hj])
    rw [updateRow_ne hi] at hij
    have hj : j ≠ j₀ := by rintro rfl; exact hij (hcol _)
    exact (hz i j hij).imp_right fun hh ↦ by simp [hi,hj,hh]
  · refine ⟨A.updateCol j₀ c,?_⟩
    ext i j
    have he : R i j = ∑ k ∈ univ.erase j₀, A i k * U k j := by
      rw [← ha,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ j₀),hrow,mul_zero,zero_add]
    rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ j₀),updateCol_self,updateRow_self]
    have hs : (∑ k ∈ univ.erase j₀, A.updateCol j₀ c i k * U.updateRow j₀ (V i₀) k j) =
        R i j := by
      rw [he]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [updateCol_ne (mem_erase.mp hk).1,updateRow_ne (mem_erase.mp hk).1]
    rw [hs,p.rem]
    ring
  · intro i j
    by_cases hi : i = j₀
    · subst i
      rw [updateRow_self,hp]
      exact p.bound _ _
    rw [updateRow_ne hi]
    exact h.bound _ _
  rw [p.cost_eq,← h.total,← add_sum_erase _ _ (mem_univ j₀),updateRow_self,hp]
  congr 1
  rw [← add_sum_erase _ (fun i ↦ g.val (U i i) / d i) (mem_univ j₀),hcol,g.zero,
    zero_div,zero_add]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [updateRow_ne (mem_erase.mp hi).1]

open scoped Classical

def active (T : Matrix I J O) := univ.filter (fun j ↦ ∃ i, T i j ≠ 0)

omit [Nonempty I] [DecidableEq J] in
theorem choose_step (g : Integral O) (W : Matrix I J O) {d : J → ℝ}
    (hd : ∀ j, 0 < d j) (hempty : ¬∀ i j, W i j = 0) :
    ∃ T a b c r, Step g W T d a b c r ∧ active T ⊂ active W := by
  push Not at hempty
  obtain ⟨i,j,hw⟩ := hempty
  obtain ⟨⟨a,b⟩,_,best⟩ := exists_max_image univ
    (fun x : I × J ↦ g.val (W x.1 x.2) / d x.2) ⟨(i,j),mem_univ _⟩
  let r := g.val (W a b) / d b
  have hr : 0 < r := (div_pos (g.pos hw) (hd j)).trans_le (best (i,j) (mem_univ _))
  have eq : g.val (W a b) = r * d b := (div_mul_cancel₀ _ (hd b).ne').symm
  have bound (x y) : g.val (W x y) ≤ r * d y :=
    (div_le_iff₀ (hd y)).mp (best (x,y) (mem_univ _))
  choose c hc using fun x ↦ g.divide (W x b) (W a b) ((bound x b).trans_eq eq.symm)
  let T := Matrix.of fun x y ↦ W x y - c x * W a y
  have step : Step g W T d a b c r :=
    ⟨hd,hr,eq,bound,fun _ _ ↦ rfl,fun x ↦ sub_eq_zero.mpr ((hc x).trans (mul_comm _ _))⟩
  have lt : active T ⊂ active W := by
    refine ⟨?_,fun sub ↦ ?_⟩
    · intro y hy
      obtain ⟨x,hx⟩ := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! hn
      exact hx (by simp [T,hn])
    have hn : W a b ≠ 0 := fun h ↦ (mul_pos hr (hd b)).ne'
      (eq.symm.trans ((congrArg _ h).trans g.zero))
    obtain ⟨x,hx⟩ := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ b,a,hn⟩))).2
    exact hx (step.clear x)
  exact ⟨T,a,b,c,r,step,lt⟩

/-- Weighted Gaussian elimination, including the rectangular and singular cases. -/
theorem eliminate (g : Integral O) (V : Matrix I J O) {d : J → ℝ} (hd : ∀ j, 0 < d j) :
    ∃ U, Presentation g V d U := by
  classical
  suffices ∀ (s : Finset J) (W : Matrix I J O), active W = s → ∃ U, Presentation g W d U by
    exact this _ V rfl
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro W hs
    by_cases hempty : ∀ i j, W i j = 0
    · have hw : W = 0 := by ext i j; exact hempty i j
      refine ⟨0,⟨⟨⟨0,by simp⟩,⟨fun _ ↦ 0,by simp⟩⟩,⟨0,by simp [hw]⟩,?_,?_⟩⟩
      · simp [g.zero]
      simp [cost_zero g W hempty,g.zero]
    obtain ⟨T,_,_,_,_,step,lt⟩ := choose_step g W hd hempty
    rw [hs] at lt
    obtain ⟨U,hu⟩ := ih _ lt T rfl
    exact ⟨_,step.extend hu⟩

end DegreeInvariants.Diagonal
