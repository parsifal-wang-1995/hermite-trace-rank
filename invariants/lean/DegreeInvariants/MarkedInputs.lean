module

public import DegreeInvariants.ProjectionBijection
public import DegreeInvariants.MarkedConfiguration

/-!
# The marked forms and scores for the six critical systems

The flag and the two integer coordinates are shared with the tensor
calculation. For j = 0, 1, 2 the last three equations are the marked
linear likelihood, covariance and squared-distance equations.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant

def experiment (line : Bool) (j : ℕ) : Input where
  x := Cone.x line
  y := Cone.y line
  h := if j = 0 then ![1,1,1,1,1] else ![13,17,19,23,29]
  l := if j = 0 then ![1,2,3,4,5] else if j = 1 then ![1,1,1,1,1] else ![2,3,5,7,11]
  c := if line then ![1,-2,1,0,0] else ![-1,3,-3,1,0]
  e := if line then ![3,-1,0,-3,1] else ![-3,8,-6,0,1]
  j := j

theorem marked_gale {K : Type*} [CommRing K] (ht : IsUnit (2:K))
    (line : Bool) (j : ℕ) (f : I → K) :
    (experiment line j).orthogonal f ↔ ∃ a b : K,
      ∀ i, f i = (experiment line j).c i * a + (experiment line j).e i * b := by
  constructor
  · intro h
    cases line
    · refine ⟨f 3,f 4,?_⟩
      norm_num [Input.orthogonal,experiment,Cone.x,Cone.y,Cone.Label,I,Fin.sum_univ_succ] at h
      obtain ⟨h₀,h₁,h₂⟩ := h
      intro i
      fin_cases i <;> norm_num [experiment]
      · apply ht.mul_left_cancel
        linear_combination 2 * h₀ - 3 * h₁ + h₂
      · linear_combination 2 * h₁ - h₂
      · apply ht.mul_left_cancel
        linear_combination h₂ - h₁
    · refine ⟨f 2,f 4,?_⟩
      norm_num [Input.orthogonal,experiment,Cone.x,Cone.y,Cone.Label,I,Fin.sum_univ_succ] at h
      obtain ⟨h₀,h₁,h₂⟩ := h
      intro i
      fin_cases i <;> norm_num [experiment]
      · linear_combination h₀ - h₁ - h₂
      · linear_combination h₁
      · linear_combination h₂
  rintro ⟨a,b,h⟩
  unfold Input.orthogonal
  simp only [h]
  cases line <;>
    norm_num [experiment,Cone.x,Cone.y,Cone.Label,I,Fin.sum_univ_succ] <;>
    (repeat' apply And.intro) <;> ring

theorem marked_ring {K : Type*} [CommRing K] (ht : IsUnit (2:K)) (line : Bool) (j : ℕ) :
    (experiment line j).Valid K := by
  refine ⟨by cases line <;> rfl,by cases line <;> rfl,?_,marked_gale ht line j⟩
  intro i
  by_cases hj : j = 0 <;> fin_cases i <;> norm_num [experiment,hj]

theorem marked_valid (K : Type*) [Field K] [CharZero K] (line : Bool) (j : ℕ) :
    (experiment line j).Valid K :=
  marked_ring (isUnit_iff_ne_zero.mpr (by norm_num)) line j

end DegreeInvariants.Eliminant
