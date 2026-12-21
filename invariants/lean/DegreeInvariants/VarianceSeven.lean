module

public import DegreeInvariants.HessianInertia

/-!
# A variance hyperplane with seven positive rational critical points

The form of the model is (x,y,z,x+y+z). The sample is (1,1,1,14).
Eliminating the single Lagrange multiplier gives two different pairs
and the symmetric point over every characteristic-zero field.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Variance

abbrev Triple (K : Type*) := Fin 3 → K

variable {K : Type*} [Field K] [CharZero K]

def point (K : Type*) [Field K] (i : Fin 7) : Triple K :=
  ![![23/12,23/12,23/12],![3,3/2,3/2],![3/2,3,3/2],![3/2,3/2,3],
    ![5/2,5/3,5/3],![5/3,5/2,5/3],![5/3,5/3,5/2]] i

def total (x : Triple K) := x 0 + x 1 + x 2

def good (x : Triple K) : Prop :=
  ∃ l : K, (∀ i, l * (x i)^2 = x i - 1) ∧ l*(total x)^2 = 14 - total x

omit [CharZero K] in
theorem valid_pair {x y l : K} (hx : l*x^2 = x-1) (hy : l*y^2 = y-1) (ne : x ≠ y) :
    l*(x+y) = 1 ∧ x*y=x+y := by
  have h : (x-y)*(l*(x+y)-1) = 0 := by linear_combination hx - hy
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))
  exact ⟨e,by linear_combination -(x+y) * hx + x^2 * e⟩

private theorem symmetric {x l : K} (hx : l*x^2 = x-1)
    (hs : l*(x+x+x)^2 = 14-(x+x+x)) : x = 23/12 := by
  apply (eq_div_iff (by norm_num : (12:K) ≠ 0)).mpr
  linear_combination hs - 9 * hx

private theorem two {x y l : K} (hx : l*x^2 = x-1) (hy : l*y^2 = y-1)
    (hs : l*(x+x+y)^2 = 14-(x+x+y)) (hne : x ≠ y) :
    (x = 3/2 ∧ y = 3) ∨ (x = 5/3 ∧ y = 5/2) := by
  obtain ⟨h,e⟩ := valid_pair hx hy hne
  have hu : 2*y+6*x=15 := by
    linear_combination hs - 4 * hx - hy - 4*l*e - 4*h
  have hp : (2*x-3)*(3*x-5)=0 := by linear_combination (x-1)*hu - 2*e
  rcases mul_eq_zero.mp hp with ha|ha
  · left
    constructor
    · apply (eq_div_iff (by norm_num : (2:K) ≠ 0)).mpr
      linear_combination ha
    linear_combination hu/2 - 3*ha/2
  right
  constructor
  · apply (eq_div_iff (by norm_num : (3:K) ≠ 0)).mpr
    linear_combination ha
  apply (eq_div_iff (by norm_num : (2:K) ≠ 0)).mpr
  linear_combination hu - 2*ha

theorem listed (K : Type*) [Field K] [CharZero K] (i : Fin 7) : good (point K i) := by
  refine ⟨![132/529,2/9,2/9,2/9,6/25,6/25,6/25] i,?_,?_⟩
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [point]
  fin_cases i <;> norm_num [total,point]

theorem complete {x : Triple K} (hx : good x) : ∃ i, point K i = x := by
  obtain ⟨l,h,e⟩ := hx
  unfold total at e
  by_cases h₁ : x 0 = x 1
  · rw [← h₁] at e
    by_cases h₂ : x 0 = x 2
    · rw [← h₂] at e
      have h0 := symmetric (h 0) e
      exact ⟨0,by funext i; fin_cases i <;> simp [point,← h₁,← h₂,h0]⟩
    rcases two (h 0) (h 2) e h₂ with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨3,by funext i; fin_cases i <;> simp [point,← h₁,a,b]⟩
    exact ⟨6,by funext i; fin_cases i <;> simp [point,← h₁,a,b]⟩
  by_cases h₂ : x 0 = x 2
  · rw [← h₂,add_right_comm] at e
    rcases two (h 0) (h 1) e h₁ with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨2,by funext i; fin_cases i <;> simp [point,← h₂,a,b]⟩
    exact ⟨5,by funext i; fin_cases i <;> simp [point,← h₂,a,b]⟩
  have h₃ : x 1 = x 2 := by
    have a := (valid_pair (h 0) (h 1) h₁).1
    have b := (valid_pair (h 0) (h 2) h₂).1
    exact add_left_cancel (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one a) (a.trans b.symm))
  rw [← h₃,add_comm (x 0),add_right_comm] at e
  rcases two (h 1) (h 0) e (Ne.symm h₁) with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨1,by funext i; fin_cases i <;> simp [point,← h₃,a,b]⟩
  exact ⟨4,by funext i; fin_cases i <;> simp [point,← h₃,a,b]⟩

theorem distinct (K : Type*) [Field K] [CharZero K] : Function.Injective (point K) := by
  intro i j h
  have a := congrFun h 0
  have b := congrFun h 1
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | solve | norm_num [point] at a
    | solve | norm_num [point] at b

def solutions (K : Type*) [Field K] [CharZero K] : Fin 7 ≃ {x : Triple K // good x} :=
  Equiv.ofBijective (fun i ↦ ⟨point K i, listed K i⟩)
    ⟨fun _ _ h ↦ distinct K (congrArg Subtype.val h),fun x ↦
      (complete x.property).imp fun _ h ↦ Subtype.ext h⟩

theorem seven (K : Type*) [Field K] [CharZero K] : Nat.card {x : Triple K // good x} = 7 :=
  (Nat.card_congr (solutions K)).symm.trans (Nat.card_fin _)

end DegreeInvariants.Variance
