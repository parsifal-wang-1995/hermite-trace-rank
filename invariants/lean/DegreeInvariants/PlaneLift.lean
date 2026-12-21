module

public import DegreeInvariants.PlaneProjection
public import DegreeInvariants.GoodReduction

/-!
# Cramer's rule over the univariate eliminant

Clear the chart denominator once, before taking any determinant.
Two exact divisibilities imply the remaining equations. Three exclusions
prevent a pole, a singular pivot and a zero scaling parameter.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant

def Plan.cleared (d : Plan) (s : Input) (i : I) : Row U :=
  let f := add (mul d.den [1,s.x i]) (scale (s.y i) d.num)
  let u := power f (s.j+1)
  ⟨[s.h i],scale (s.c i) u,scale (s.e i) u,scale (s.l i) f⟩

def Plan.pivot (d : Plan) (s : Input) :=
  let a := d.cleared s
  uni.pivot (a 0) (a 3) (a 4)

def Plan.first (d : Plan) (s : Input) :=
  let a := d.cleared s
  uni.first (a 0) (a 3) (a 4)

def Plan.residual (d : Plan) (s : Input) (i : I) :=
  let a := d.cleared s
  uni.residual (a 0) (a 3) (a 4) (a i)

structure Backward where
  den : Exclusion
  pivot : Exclusion
  first : Exclusion
  one : U
  two : U

def Backward.test (w : Backward) (m : ℕ) (s : Input) (d : Plan) :=
  w.den.test m d.p d.den &&
  w.pivot.test m d.p (d.pivot s) &&
  w.first.test m d.p (d.first s) &&
  isZero (sub (d.residual s 1) (mul d.p w.one)) &&
  isZero (sub (d.residual s 2) (mul d.p w.two))

noncomputable section
section
variable {K : Type*} [CommRing K] {s : Input} {d : Plan} {z r t a b : K}

def Plan.data (d : Plan) (s : Input) (z : K) (i : I) := (d.cleared s i).send (val z)

theorem Plan.homogeneous (hr : r * val z d.den = val z d.num) (i : I) :
    d.data s z i = s.row (val z d.den * s.form z r i) i := by
  have hf : val z (add (mul d.den [1,s.x i]) (scale (s.y i) d.num)) =
      val z d.den * s.form z r i := by
    simp only [val_add,val_mul,val_scale,val_cons,Int.cast_one,val_nil,← hr,Input.form]
    ring
  simp only [data,cleared,Input.row,Row.send,val_one,val_scale,val_pow,hf]

end

variable {K : Type*} [Field K] {s : Input} {d : Plan} {z r t a b : K}

theorem Plan.up (hr : r * val z d.den = val z d.num) (h : s.fits z r t a b)
    (i : I) : (d.data s z i).holds
      (val z d.den * t) (a / val z d.den^s.j) (b / val z d.den^s.j) := by
  rw [homogeneous hr]
  by_cases hq : val z d.den = 0
  · simp [Row.holds,Input.row,hq]
  specialize h i
  simp only [Input.row,Row.holds,mul_pow] at h ⊢
  rw [pow_succ (val z d.den)]
  field_simp
  linear_combination h

theorem Plan.down (hr : r * val z d.den = val z d.num) (hn : val z d.den ≠ 0)
    (h : ∀ i, (d.data s z i).holds t a b) :
    s.fits z r (t / val z d.den) (a * val z d.den^s.j) (b * val z d.den^s.j) := by
  intro i
  specialize h i
  rw [homogeneous hr] at h
  simp only [Input.row,Row.holds,mul_pow] at h ⊢
  rw [pow_succ (val z d.den)] at h
  field_simp
  linear_combination h

variable [CharZero K] {m : ℕ} [Fact (Nat.Prime m)] {w : Backward}

theorem Backward.valid (hw : w.test m s d) (hz : val z d.p = 0) :
    let f := d.data s z
    val z d.den ≠ 0 ∧ ops.pivot (f 0) (f 3) (f 4) ≠ 0 ∧
    ops.first (f 0) (f 3) (f 4) ≠ 0 ∧
    ∀ i, ops.residual (f 0) (f 3) (f 4) (f i) = 0 := by
  simp only [test,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨hden,hp⟩,hf⟩,h₁⟩,h₂⟩ := hw
  have he := Exclusion.nonzero hp hz
  have ht := Exclusion.nonzero hf hz
  rw [Plan.pivot,val_pivot] at he
  rw [Plan.first,val_first] at ht
  refine ⟨Exclusion.nonzero hden hz,he,ht,?_⟩
  have hh := pivot_residuals (d.data s z 0) (d.data s z 3) (d.data s z 4)
  have h1 := val_zero z h₁
  have h2 := val_zero z h₂
  rw [val_sub,val_mul,hz,zero_mul,sub_zero,Plan.residual,val_residual] at h1 h2
  intro i
  fin_cases i
  · exact hh.1
  · exact h1
  · exact h2
  · exact hh.2.1
  · exact hh.2.2

theorem Backward.lift (hw : w.test m s d) (hz : val z d.p = 0) :
    ∃ r t a b : K, t ≠ 0 ∧ s.fits z r t a b := by
  obtain ⟨hq,hp,hf,hh⟩ := valid hw hz
  have hr := div_mul_cancel₀ (val z d.num) hq
  exact ⟨_,_,_,_,div_ne_zero (div_ne_zero hf hp) hq,
    Plan.down hr hq (fun i ↦ inverse_row hp (hh i))⟩

theorem Backward.unique (hw : w.test m s d) (hz : val z d.p = 0)
    (hr : r * val z d.den = val z d.num) (h : s.fits z r t a b)
    {r' t' a' b' : K} (hr' : r' * val z d.den = val z d.num)
    (h' : s.fits z r' t' a' b') : r = r' ∧ t = t' := by
  obtain ⟨hq,hp,_,_⟩ := valid hw hz
  have e := (linear_cramer (Plan.up hr h 0) (Plan.up hr h 3) (Plan.up hr h 4)).1
  have e' := (linear_cramer (Plan.up hr' h' 0) (Plan.up hr' h' 3) (Plan.up hr' h' 4)).1
  exact ⟨mul_right_cancel₀ hq (hr.trans hr'.symm),
    mul_left_cancel₀ hq (mul_left_cancel₀ hp (e.symm.trans e'))⟩

end
end DegreeInvariants.Eliminant
