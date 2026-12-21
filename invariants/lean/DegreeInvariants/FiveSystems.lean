module

public import DegreeInvariants.RankSignature
public import DegreeInvariants.Parabola0Projection
public import DegreeInvariants.Parabola1Projection
public import DegreeInvariants.Parabola2Projection
public import DegreeInvariants.Triple0Projection
public import DegreeInvariants.Triple1Projection
public import DegreeInvariants.Triple2Projection
public import DegreeInvariants.FiveReadings

/-!
# One labelled tensor reading controls six marked systems

These theorems prove the comparison for the specified coefficients.
The comparison of the formal degree transforms holds for every j.
A separate geometric theorem is needed for generic coefficients.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open RealBlocks

theorem marked_quot (b : Bool) (j : ℕ) :
    (experiment b j).Valid ((experiment b j).Quot ℝ) := by
  apply marked_ring
  have h : IsUnit (2:ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have e := h.map (algebraMap ℝ ((experiment b j).Quot ℝ))
  rw [map_ofNat] at e
  exact e

theorem verified {b : Bool} {j n r k : ℕ} {d : Plan}
    (h : Certified (experiment b j) d 101)
    (e : Nat.card ((experiment b j).Solutions ℂ) = n ∧
         Nat.card ((experiment b j).Solutions ℝ) = r)
    (he : r + 2*k = 3*n) : Report (experiment b j) n r k := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact h.report (marked_quot _ _) (marked_valid _ _ _) (marked_valid _ _ _) e.1 e.2 he

theorem six :
    Report (experiment false 0) 6 6 6 ∧
    Report (experiment false 1) 17 1 25 ∧
    Report (experiment false 2) 34 6 48 ∧
    Report (experiment true 0) 5 5 5 ∧
    Report (experiment true 1) 13 1 19 ∧
    Report (experiment true 2) 25 5 35 :=
  ⟨verified Parabola0Projection.certified Parabola0Projection.counts rfl,
   verified Parabola1Projection.certified Parabola1Projection.counts rfl,
   verified Parabola2Projection.certified Parabola2Projection.counts rfl,
   verified Triple0Projection.certified Triple0Projection.counts rfl,
   verified Triple1Projection.certified Triple1Projection.counts rfl,
   verified Triple2Projection.certified Triple2Projection.counts rfl⟩

theorem three_fixed (line : Bool) (j : ℕ) (hj : j ≤ 2) :
    Cone.critical (Cone.linear line) j (j+1) =
      (Nat.card ((experiment line j).Solutions ℂ) : ℤ) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := six
  have a := Cone.computations.1
  have b := Cone.computations.2
  simp only [Cone.three,Prod.mk.injEq] at a b
  rcases a with ⟨a₀,a₁,a₂⟩
  rcases b with ⟨b₀,b₁,b₂⟩
  cases line <;> interval_cases j <;>
    simp only [Nat.reduceAdd,a₀,a₁,a₂,b₀,b₁,b₂,h₀.complex,h₁.complex,h₂.complex,
      h₃.complex,h₄.complex,h₅.complex] <;> rfl

variable {O : Type} [CommRing O] {g : Diagonal.Integral O} {t z : O}

theorem from_tensor (p : Diagonal.Laws g z) (h : Cone.Half g t)
    (line : Bool) (j : ℕ) (hj : j ≤ 2) :
    Cone.critical (Cone.recover (Cone.square p t line)) j (j+1) =
      (Nat.card ((experiment line j).Solutions ℂ) : ℤ) := by
  rw [Cone.recovered_rank p h,funext (Cone.ranks line)]
  exact three_fixed line j hj

theorem actual_loss (p : Diagonal.Laws g z) (h : Cone.Half g t)
    (j : ℕ) (hj : j ≤ 2) :
    (Nat.card ((experiment false j).Solutions ℂ) : ℤ) -
      (Nat.card ((experiment true j).Solutions ℂ) : ℤ) = ((j:ℤ)+1)^2 := by
  rw [← from_tensor p h false j hj,← from_tensor p h true j hj,Cone.loss p h]

end DegreeInvariants.Eliminant
