module

public import DegreeInvariants.Price

/-!
# From placed tensors at 0, 1/2, 1 to the restriction rules

Write q(T) = exp(2 Π(T)). Products multiply q. Disjoint sums on
neighboring sites add q, and disjoint sums on all three sites add √q.
Below we use the two-site rule on scalar diagonals and the three-site
rule on arbitrary disjoint blocks of an evaluation action. We derive the
prices of the source, target, extra wire and powers used in the proof.
-/

@[expose] public section
noncomputable section
open Classical
namespace DegreeInvariants.Three
variable {O : Type} [CommRing O]

def leftDiag {I : Type} (d : I → O) (_ : Unit) : Matrix I I O :=
  Matrix.of fun i j => if j = i then d i else 0

def rightId (O J : Type) [CommRing O] (j : J) : Matrix Unit J O :=
  Matrix.of fun _ k => if k = j then 1 else 0

def diag (J : Type) (c : O) : Matrix J J O :=
  Matrix.of fun i j => if j = i then c else 0

/-- Coordinate formulation of the pieces of the placed axioms used
at the midpoint. The value of a scalar π^b in these units is r^b.
Finite formats having an empty index are extended by zero. -/
structure Placed (O : Type) [CommRing O] (π : O) (r : ℝ) where
  val : {I H J : Type} → (J → Matrix I H O) → ℝ
  nonneg : ∀ {I H J : Type} [Fintype I] [Fintype H] [Fintype J]
    (T : J → Matrix I H O), 0 ≤ val T
  scalar : ∀ {I H J : Type} [Unique I] [Unique H] [Unique J]
    (T : J → Matrix I H O) (b : ℕ), (∀ i h j, T j i h = π ^ b) → val T = r ^ b
  maps : ∀ {I H A B J : Type} [Fintype I] [Fintype H] [Fintype A] [Fintype B] [Fintype J]
    (T : J → Matrix I H O) (L : Matrix A I O) (R : Matrix H B O),
    val (fun j => L * T j * R) ≤ val T
  product : ∀ {I H J A B C M N P : Type}
    [Fintype I] [Fintype H] [Fintype J] [Fintype A] [Fintype B] [Fintype C]
    [Fintype M] [Fintype N] [Fintype P]
    (T : J → Matrix I H O) (U : C → Matrix A B O) (V : P → Matrix M N O)
    (l : I × A ≃ M) (m : H × B ≃ N) (n : J × C ≃ P),
    (∀ x y z, V (n z) (l x) (m y) = T z.1 x.1 y.1 * U z.2 x.2 y.2) →
      val V = val T * val U
  firstPair : ∀ {I : Type} [Fintype I] (h : I → ℕ),
    val (leftDiag (fun i => π ^ h i)) = ∑ i, r ^ h i
  lastPair : ∀ (J : Type) [Fintype J], val (rightId O J) = Fintype.card J
  disjoint : ∀ {L J : Type} [Fintype L] [Fintype J] {S : L → Type} [∀ i, Fintype (S i)]
    (V : Matrix J J O) (W : ∀ i, Matrix (S i) (S i) O)
    (e : (Σ i, S i) ≃ J),
    (∀ i x y, V (e ⟨i,x⟩) (e ⟨i,y⟩) = W i x y) →
    (∀ i j, i ≠ j → ∀ x y, V (e ⟨i,x⟩) (e ⟨j,y⟩) = 0) →
      Real.sqrt (val (copy V)) = ∑ i, Real.sqrt (val (copy (W i)))

namespace Placed
variable {π : O} {r : ℝ} (p : Placed O π r)
  {I J : Type} [Fintype I] [Fintype J]

theorem firstId (G : Type) [Fintype G] :
    p.val (leftDiag (fun _ : G => (1:O))) = Fintype.card G := by
  simpa using p.firstPair (fun _ : G => 0)

theorem triple (J : Type) [Fintype J] (b : ℕ) :
    p.val (copy (diag J (π ^ b))) = (Fintype.card J : ℝ)^2 * r^b := by
  let W := fun _ : J => diag Unit (π^b)
  let e := (Equiv.sigmaEquivProd J Unit).trans (Equiv.prodUnique J Unit)
  have h := p.disjoint (diag J (π^b)) W e (by
    intro i x y
    simp [diag,W,e]) (by
    intro i j ne x y
    simp [diag,e,ne.symm])
  have a : ∀ j, p.val (copy (W j)) = r^b :=
    fun j => p.scalar _ b (by intro i k l; simp [W,copy,diag])
  have nn : 0 ≤ r^b := by
    have s := p.scalar (copy (diag Unit (π ^ b))) b (by intro i k l; simp [copy,diag])
    exact s ▸ p.nonneg _
  simp only [a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [← Real.sq_sqrt (p.nonneg (copy (diag J (π ^ b)))),h,mul_pow,Real.sq_sqrt nn]

theorem source_price (J : Type) [Fintype J] (h : I → ℕ) :
    p.val (source J (fun i => π ^ h i)) = (Fintype.card J : ℝ) * ∑ i, r ^ h i := by
  rw [mul_comm,← p.firstPair h,← p.lastPair J]
  apply p.product _ _ _ (Equiv.prodUnique I Unit) (Equiv.refl _) (Equiv.uniqueProd J Unit)
  rintro ⟨x,_⟩ ⟨y,t⟩ ⟨_,z⟩
  by_cases u : y = x <;> by_cases v : t = z <;>
    simp [source,leftDiag,rightId,u,v]

theorem target_price (J P : Type) [Fintype J] [Fintype P] (b : ℕ) :
    p.val (target J P (π ^ b)) =
      (Fintype.card J : ℝ)^2 * r^b * Fintype.card P := by
  rw [← p.triple J b,← p.firstId P]
  apply p.product _ _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.prodUnique J Unit)
  rintro ⟨i,a⟩ ⟨j,d⟩ ⟨z,_⟩
  simp [target,copy,diag,leftDiag]
  split_ifs <;> simp_all

theorem wire_price (V : Matrix I J O) (G : Type) [Fintype G] :
    p.val (wire G (copy V)) = p.val (copy V) * Fintype.card G := by
  rw [← p.firstId G]
  apply p.product _ _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.prodUnique J Unit)
  rintro ⟨i,a⟩ ⟨j,d⟩ ⟨z,_⟩
  by_cases h : d = a <;> simp [wire,leftDiag,h]

theorem power_price (V : Matrix I J O) (n : ℕ) :
    p.val (copy (power V n)) = p.val (copy V) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,← pow_zero r]
    apply p.scalar
    intro x y z
    simp [copy,power,Subsingleton.elim y z]
  | succ n ih =>
    rw [pow_succ',← ih]
    apply p.product _ _ _ (Fin.consEquiv (fun _ => I)) (Fin.consEquiv (fun _ => J))
      (Fin.consEquiv (fun _ => J))
    rintro ⟨i,a⟩ ⟨j,d⟩ ⟨z,t⟩
    simp only [copy,power,Matrix.of_apply,
      Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    split_ifs <;> simp_all

/-- The exact rules used for the transitive-block proof now follow
from the simpler midpoint axioms above. -/
def rules : Rules O π r 1 where
  val := p.val
  nonneg := p.nonneg
  maps := p.maps
  mapRight := by
    intro I H B J _ _ _ _ T R
    simpa only [Matrix.one_mul] using p.maps T (1 : Matrix I I O) R
  sourceVal := by
    intro I _ J _ _ h
    rw [Real.rpow_one]
    exact p.source_price J h
  targetVal := by
    intro J P _ _ _ b
    rw [p.target_price,Real.rpow_one]
    ring
  wireVal := p.wire_price
  powerVal := p.power_price

end Placed
end DegreeInvariants.Three
