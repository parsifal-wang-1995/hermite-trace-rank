module

public import DegreeInvariants.DecicLift
public import DegreeInvariants.WeightedStarts

/-!
# An integer section of the exponential coefficients with twenty real points

Here x, y, z are H₁, H₂, H₃. The higher H's are computed in the
same recurrence. The equations are H₄ = 5 - 6 H₂,
H₅ = -27 H₁ - 13 H₃ and H₆ = -2 + 3 H₂.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.LocalSparse

def h₄ (x y z : ℝ) := x^4/4 - x^2*y + x*z + y^2/2

def h₅ (x y z : ℝ) := x^5/20 - x*y^2/2 + y*z

def h₆ (x y z : ℝ) := -x^6/30 + x^4*y/4 - x^2*y^2/2 + y^3/6 + z^2/2

theorem jets (x y z : ℝ) :
    let b := 2*y-x^2
    let c := 3*z-3*x*y+x^3
    2*y=x*x+b ∧ 3*z=x*y+b*x+c ∧ 4*h₄ x y z=x*z+b*y+c*x ∧
    5*h₅ x y z=x*h₄ x y z+b*z+c*y ∧
    6*h₆ x y z=x*h₅ x y z+b*h₄ x y z+c*z := by
  dsimp only [h₄,h₅,h₆]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

def equations (p : ℝ × ℝ × ℝ) : Prop :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2
  h₄ x y z = 5-6*y ∧ h₅ x y z = -27*x-13*z ∧ h₆ x y z = -2+3*y

def lift (x : ℝ) : ℝ × ℝ × ℝ :=
  let y := numer (x^2) / denom (x^2)
  (x,y,prodXZ (x^2) y/x)

theorem lifted {x : ℝ} (hx : x ≠ 0) (h : decic (x^2) = 0) :
    equations (lift x) := by
  obtain ⟨hf,hg⟩ := rational_y h
  generalize hy : numer (x^2)/denom (x^2) = y at hf hg
  dsimp only [equations,lift]
  rw [hy]
  refine ⟨?_,?_,?_⟩
  · unfold h₄ prodXZ
    field_simp
    ring
  · unfold h₅
    unfold fifth at hf
    apply mul_left_cancel₀ hx
    linear_combination (norm := (field_simp; ring)) hf
  · unfold h₆
    unfold sixth at hg
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination (norm := (field_simp; ring)) hg

def signedRoot (u : Fin 10 → ℝ) (p : Fin 10 × Bool) : ℝ :=
  if p.2 then -Real.sqrt (u p.1) else Real.sqrt (u p.1)

theorem squared (u : Fin 10 → ℝ) (hu : ∀ i, 0 < u i) (p : Fin 10 × Bool) :
    signedRoot u p ^ 2 = u p.1 := by
  unfold signedRoot
  split <;> simp [Real.sq_sqrt (hu _).le]

theorem distinct (u : Fin 10 → ℝ) (hu : ∀ i, 0 < u i) (hs : StrictMono u) :
    Function.Injective (signedRoot u) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e := congrArg (fun a : ℝ ↦ a^2) h
  change signedRoot _ _ ^ 2 = signedRoot _ _ ^ 2 at e
  rw [squared u hu,squared u hu] at e
  have : i = j := hs.injective e
  subst j
  have hp := Real.sqrt_pos_of_pos (hu i)
  cases x <;> cases y <;> first | rfl | simp [signedRoot] at h; linarith

theorem twenty :
    ∃ f : Fin 10 × Bool → ℝ × ℝ × ℝ, Function.Injective f ∧ ∀ p, equations (f p) := by
  obtain ⟨u,hs,h⟩ := ten_positive
  have hu (i : Fin 10) := (h i).1
  refine ⟨lift ∘ signedRoot u,?_,?_⟩
  · exact fun _ _ e ↦ distinct u hu hs (congrArg Prod.fst e)
  intro p
  have e := squared u hu p
  have hn : signedRoot u p ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at e
    exact (hu p.1).ne e
  exact lifted hn (by rw [e];exact (h _).2)

end DegreeInvariants.LocalSparse
