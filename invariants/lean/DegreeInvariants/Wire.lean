module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A finite restriction at three collinear sites

All matrices in this file live over the integral coefficient ring. The third
leg is the parameter j of a matrix slice. We use every translate of a column
basis, keeping the extra copies as an output wire. Thus there is no covering
error in the comparison at an individual threshold.
-/

noncomputable section
open Classical
namespace DegreeInvariants.Three

variable {O I J D P G : Type} [CommRing O]

/-- The j-th slice of the evaluation action, with the two sheet labels equal. -/
def copy (V : Matrix I J O) (j : J) : Matrix I J O :=
  Matrix.of fun i l => if l = j then V i j else 0

/-- Adjoin a wire between the first two sites. -/
def wire (G : Type) {H : Type} (T : J → Matrix I H O) (j : J) :
    Matrix (I × G) (H × G) O :=
  Matrix.of fun x y => if y.2 = x.2 then T j x.1 y.1 else 0

/-- A scaled three-party diagonal with a wire of multiplicity P on sites 0,a. -/
def target (J P : Type) (c : O) (j : J) : Matrix (J × P) (J × P) O :=
  Matrix.of fun x y => if y.1 = j ∧ x = y then c else 0

/-- The diagonal of the row weights, times a wire on sites a,1. -/
def source (J : Type) (d : I → O) (j : J) : Matrix I (I × J) O :=
  Matrix.of fun i x => if x = (i,j) then d i else 0

/-- Row scaling before copying the sheet label. -/
def scale (d : I → O) (U : Matrix I J O) : Matrix I J O :=
  Matrix.of fun i j => d i * U i j

/-- The integral upper restriction of the proof. -/
theorem upper_map [Fintype I] [Fintype J] (U : Matrix I J O) (d : I → O) :
    ∃ B : Matrix (I × J) J O, ∀ j, source J d j * B = copy (scale d U) j := by
  refine ⟨Matrix.of (fun x j => if j = x.2 then U x.1 j else 0), ?_⟩
  intro j
  ext i l
  rw [Matrix.mul_apply, Fintype.sum_eq_single (i,j)]
  · by_cases he : l = j
    · subst l; simp [source,scale,copy]
    · simp [source,copy,he]
  · intro p hp
    simp [source,hp]

section Orbit
variable [Group G] [MulAction G J]

/-- The incidence relation has constant fiber size over the column set. -/
theorem label_equiv [Nonempty J] (p : D → J)
    (tr : ∀ x y : J, ∃ g : G, g • x = y) :
    ∃ (P : Type) (e : J × P ≃ G × D), ∀ x, (e x).1 • p (e x).2 = x.1 := by
  let f (x : G × D) := x.1 • p x.2
  let F (j : J) := {x : G × D // f x = j}
  let j₀ := Classical.arbitrary J
  choose a ha using tr j₀
  let e (j : J) : F j₀ ≃ F j := {
    toFun := fun x => ⟨(a j * x.val.1, x.val.2), by
      show (a j * x.val.1) • p x.val.2 = j
      rw [mul_smul, show x.val.1 • p x.val.2 = j₀ from x.property, ha]⟩
    invFun := fun x => ⟨((a j)⁻¹ * x.val.1, x.val.2), by
      show ((a j)⁻¹ * x.val.1) • p x.val.2 = j₀
      rw [mul_smul, show x.val.1 • p x.val.2 = j from x.property]
      exact (congrArg (fun k => (a j)⁻¹ • k) (ha j).symm).trans (inv_smul_smul _ _)⟩
    left_inv := by intro x; apply Subtype.ext; simp
    right_inv := by intro x; apply Subtype.ext; simp
  }
  let u := ((Equiv.sigmaEquivProd J (F j₀)).symm.trans
    (Equiv.sigmaCongrRight (β₁ := fun _ => F j₀) (β₂ := F) e)).trans
      (Equiv.sigmaFiberEquiv f)
  exact ⟨F j₀,u,fun x => (e x.1 x.2).property⟩

/-- Each translate has its own integral decoder, with a single scalar c
common to all of them. Equality is asserted on the selected columns only. -/
def Decodes [Fintype I] (V : Matrix I J O) (p : D → J) (c : O)
    (L : G → D → I → O) : Prop :=
  ∀ g : G, ∀ u v : D, (∑ i, L g u i * V i (g • p v)) = if u = v then c else 0

/-- A direct verification of both site maps, including their off-diagonal entries. -/
theorem lower_maps [Fintype I] [Fintype J] [Fintype G]
    (V : Matrix I J O) (p : D → J) (c : O) (L : G → D → I → O)
    (dec : Decodes V p c L)
    (e : J × P ≃ G × D) (he : ∀ x, (e x).1 • p (e x).2 = x.1) :
    ∃ (A : Matrix (J × P) (I × G) O) (B : Matrix (J × G) (J × P) O),
      ∀ j, A * wire G (copy V) j * B = target J P c j := by
  let A : Matrix (J × P) (I × G) O :=
    Matrix.of fun x ig => if ig.2 = (e x).1 then L (e x).1 (e x).2 ig.1 else 0
  let B : Matrix (J × G) (J × P) O :=
    Matrix.of fun jg y => if jg = (y.1,(e y).1) then 1 else 0
  refine ⟨A,B,?_⟩
  intro j
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (y.1,(e y).1)]
  · have hb : B (y.1,(e y).1) y = 1 := by simp [B]
    rw [hb, mul_one, Matrix.mul_apply, Fintype.sum_prod_type]
    have hcollapse : ∀ i, (∑ g, A x (i,g) * wire G (copy V) j (i,g) (y.1,(e y).1)) =
        A x (i,(e y).1) * copy V j i y.1 := by
      intro i
      simp [wire, mul_ite]
    simp_rw [hcollapse]
    by_cases hj : y.1 = j
    · subst j
      by_cases hg : (e y).1 = (e x).1
      · have eq : (e x).2 = (e y).2 ↔ x = y :=
          ⟨fun h => e.injective (Prod.ext hg.symm h), fun h => by rw [h]⟩
        have hd := dec (e x).1 (e x).2 (e y).2
        rw [← hg, he y] at hd
        simpa only [A, copy, target, Matrix.of_apply, hg, eq, ite_true,
          true_and] using hd
      · have hne : x ≠ y := by rintro rfl; exact hg rfl
        simp [A, target, hg, hne]
    · simp [copy, target, hj]
  · intro z hz
    simp [B,hz]

end Orbit
end DegreeInvariants.Three
