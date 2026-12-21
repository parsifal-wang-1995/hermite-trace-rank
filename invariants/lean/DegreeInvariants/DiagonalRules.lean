module

public import DegreeInvariants.IntegralGauge
public import DegreeInvariants.Placed

/-!
# The midpoint rules used in the direct proof

Keep the original coordinate axioms of Three.Placed. Apply the
adjacent-site diagonal rule to arbitrary scalar entries and
the three-site direct sum rule to equally sized matrix blocks.
The value is Q = exp(2 Π). No price or transitive-block identity is assumed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Three Finset
open scoped Classical

variable {O I H J : Type} [CommRing O]

def lastDiag (b : J → O) (j : J) : Matrix Unit J O :=
  Matrix.of fun _ k ↦ if k = j then b j else 0

def blocks (T : J → Matrix I H O) (j : J) : Matrix (J × I) (J × H) O :=
  Matrix.of fun x y ↦ if x.1 = j ∧ y.1 = j then T j x.2 y.2 else 0

def supply (a : I → O) (b : J → O) (j : J) : Matrix I (I × J) O :=
  Matrix.of fun i x ↦ if x = (i,j) then a i * b j else 0

structure Laws (g : Integral O) (π : O) extends Three.Placed O π (g.val π) where
  first : ∀ {I : Type} [Fintype I] (a : I → O), val (leftDiag a) = ∑ i, g.val (a i)
  last : ∀ {J : Type} [Fintype J] (b : J → O), val (lastDiag b) = ∑ j, g.val (b j)
  sum : ∀ {I H J : Type} [Fintype I] [Fintype H] [Fintype J] (T : J → Matrix I H O),
    Real.sqrt (val (blocks T)) = ∑ j, Real.sqrt (val (fun _ : Unit ↦ T j))

namespace Laws
variable {g : Integral O} {π : O} (p : Laws g π) [Fintype I] [Fintype J]

theorem supply_price (a : I → O) (b : J → O) :
    p.val (supply a b) = (∑ i, g.val (a i)) * ∑ j, g.val (b j) := by
  rw [← p.first a,← p.last b]
  apply p.product _ _ _ (Equiv.prodUnique I Unit) (Equiv.refl _) (Equiv.uniqueProd J Unit)
  rintro ⟨x,_⟩ ⟨y,t⟩ ⟨_,z⟩
  by_cases u : y = x <;> by_cases v : t = z <;> simp [supply,leftDiag,lastDiag,u,v]

theorem scalar_price (V : Matrix I J O) (x : O) :
    p.val (copy (x • V)) = g.val x * p.val (copy V) := by
  have h : p.val (leftDiag (fun _ : Unit ↦ x)) = g.val x := by rw [p.first]; simp
  rw [← h]
  apply p.product _ _ _ (Equiv.uniqueProd I Unit) (Equiv.uniqueProd J Unit)
    (Equiv.uniqueProd J Unit)
  rintro ⟨_,i⟩ ⟨_,j⟩ ⟨_,k⟩
  by_cases e : j = k <;> simp [copy,leftDiag,e]

theorem diagonal_price (u : J → I → O) :
    Real.sqrt (p.val (blocks (fun j ↦ leftDiag (u j) ()))) =
      ∑ j, Real.sqrt (∑ i, g.val (u j i)) := by
  rw [p.sum]
  exact sum_congr rfl fun j _ ↦ congrArg Real.sqrt (p.first (u j))

theorem rows {K : Type} [Fintype K] (V : Matrix I J O) (A : Matrix K I O) :
    p.val (copy (A*V)) ≤ p.val (copy V) := by
  have h : (fun j ↦ A * copy V j * (1 : Matrix J J O)) = copy (A*V) := by
    funext j
    rw [Matrix.mul_one]
    ext i l
    by_cases e : l = j
    · subst l
      simp [Matrix.mul_apply,copy]
    simp [Matrix.mul_apply,copy,e]
  rw [← h]
  exact p.maps _ _ _

theorem integral_upper (V : Matrix I J O) (a : I → O) (b : J → O)
    (h : ∀ i j, g.val (V i j) ≤ g.val (a i) * g.val (b j)) :
    p.val (copy V) ≤ (∑ i, g.val (a i)) * ∑ j, g.val (b j) := by
  choose c hc using fun i j ↦ g.divide _ _ ((h i j).trans_eq (g.mul _ _).symm)
  let B : Matrix (I × J) J O := Matrix.of fun x j ↦ if j = x.2 then c x.1 j else 0
  have eq : (fun j ↦ (1 : Matrix I I O) * supply a b j * B) = copy V := by
    funext j
    rw [Matrix.one_mul]
    ext i l
    rw [Matrix.mul_apply,Fintype.sum_eq_single (i,j)]
    · by_cases e : l = j
      · subst l
        simp [supply,B,copy,hc]
      simp [supply,B,copy,e]
    intro z hz
    simp [supply,hz]
  rw [← eq,← p.supply_price]
  exact p.maps _ _ _

end Laws
end DegreeInvariants.Diagonal
