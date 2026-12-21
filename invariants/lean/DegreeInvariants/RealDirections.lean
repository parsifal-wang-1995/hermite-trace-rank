module

public import DegreeInvariants.CubicComparison

/-!
# Signs on the two complementary coordinate spaces

For a linear functional positive on the nonzero idempotents, restrict
to real coordinates or to purely imaginary coordinates. No formula for
the value of that functional on the imaginary axes is required.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Cubic
open RealBlocks Module Finset
attribute [local ext] Complex.ext

section
variable (J L : Type)

def rePart : Blocks J L →ₗ[ℝ] (J ⊕ L → ℝ) where
  toFun x := Sum.elim x.1 (fun i ↦ (x.2 i).re)
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' c x := by funext i; cases i <;> simp

def imPart : Blocks J L →ₗ[ℝ] (L → ℝ) where
  toFun x := fun i ↦ (x.2 i).im
  map_add' x y := rfl
  map_smul' c x := by funext i; simp

def putReal : (J ⊕ L → ℝ) →ₗ[ℝ] Blocks J L where
  toFun x := (fun i ↦ x (.inl i),fun i ↦ ⟨x (.inr i),0⟩)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def putImag : (L → ℝ) →ₗ[ℝ] Blocks J L where
  toFun x := (0,fun i ↦ ⟨0,x i⟩)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def onlyImag (x : L → ℝ) : J ⊕ L → ℝ := Sum.elim (fun _ ↦ 0) x

end
variable {J L : Type}

theorem real_inj : Function.Injective (putReal J L) := by
  have h : Function.LeftInverse (rePart J L) (putReal J L) := by
    intro x
    funext j
    cases j <;> rfl
  exact h.injective

theorem real_square (x : J ⊕ L → ℝ) :
    putReal J L x * putReal J L x = putReal J L (x*x) := by
  ext <;> simp [putReal,Complex.mul_re,Complex.mul_im]

theorem imag_square (x : L → ℝ) :
    putImag J L x * putImag J L x = -putReal J L (onlyImag J L (x*x)) := by
  ext <;> simp [putImag,putReal,onlyImag,Complex.mul_re,Complex.mul_im]

theorem is_real {x : Blocks J L} (h : imPart J L x = 0) :
    putReal J L (rePart J L x) = x := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  exact Complex.ext rfl (congrFun h i).symm

theorem is_imag {x : Blocks J L} (h : rePart J L x = 0) :
    putImag J L (imPart J L x) = x := by
  apply Prod.ext
  · exact funext fun i ↦ (congrFun h (.inl i)).symm
  exact funext fun i ↦ Complex.ext (congrFun h (.inr i)).symm rfl

variable [Fintype J] [Fintype L] {A : Type} [CommRing A] [Algebra ℝ A]
  [FiniteDimensional ℝ A] {π : A →ₐ[ℝ] Blocks J L}

theorem NilMap.real_pos (h : NilMap π) {x : J ⊕ L → ℝ} (hx : x ≠ 0) :
    0 < h.weight (putReal J L x * putReal J L x) := by
  classical
  let e (i : J ⊕ L) := (Pi.single i 1 : J ⊕ L → ℝ)
  have he (i) : 0 < h.weight (putReal J L (e i)) := by
    apply h.positive
    · rw [IsIdempotentElem,real_square]
      simp only [e,← Pi.single_mul,mul_one]
    intro z
    have eq := real_inj (z.trans (map_zero _).symm)
    have hh : (1:ℝ) = 0 := by simpa [e] using congrFun eq i
    exact one_ne_zero hh
  have hv : x * x = ∑ i, (x i * x i) • e i := by
    ext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  rw [real_square,hv,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply sum_pos'
  · exact fun i _ ↦ mul_nonneg (mul_self_nonneg _) (he i).le
  have : ∃ i, x i ≠ 0 := by by_contra! e; exact hx (funext e)
  obtain ⟨i,hi⟩ := this
  exact ⟨i,mem_univ _,mul_pos (mul_self_pos.mpr hi) (he i)⟩

theorem NilMap.imag_neg (h : NilMap π) {x : L → ℝ} (hx : x ≠ 0) :
    h.weight (putImag J L x * putImag J L x) < 0 := by
  have hn : onlyImag J L x ≠ 0 := by
    intro he
    exact hx (funext fun i ↦ congrFun he (.inr i))
  have e : onlyImag J L (x*x) = onlyImag J L x * onlyImag J L x := by
    funext j
    cases j <;> simp [onlyImag]
  rw [imag_square,e,← real_square,map_neg,neg_lt_zero]
  exact h.real_pos hn

end DegreeInvariants.Cubic
