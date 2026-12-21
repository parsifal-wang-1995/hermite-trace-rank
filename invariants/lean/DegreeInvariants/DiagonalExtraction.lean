module

public import DegreeInvariants.DiagonalRules
public import DegreeInvariants.PriceElimination

/-!
# Extracting the diagonals of many triangular presentations at once

The input has an extra wire from the first to the middle site,
with one label per presentation and one label per height.
Columns with equal height have no interaction off the diagonal.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Three Finset
open scoped Classical

variable {O I J G D : Type} [CommRing O] [Fintype I] [Fintype J] [Fintype G] [Fintype D]

theorem extract (V : Matrix I J O) (U : G → Matrix J J O) (L : G → Matrix J I O)
    (k : G → J → D) (hl : ∀ z, L z * V = U z)
    (hk : ∀ z i j, k z i = k z j → U z i j ≠ 0 → i = j) :
    ∃ (A : Matrix (J × G) (I × (G × D)) O) (B : Matrix (J × (G × D)) (J × G) O),
      (fun j ↦ A * wire (G × D) (copy V) j * B) =
        blocks (fun j ↦ leftDiag (fun z ↦ U z j j) ()) := by
  let label (x : J × G) := (x.2,k x.2 x.1)
  let A : Matrix (J × G) (I × (G × D)) O :=
    Matrix.of fun x y ↦ if y.2 = label x then L x.2 x.1 y.1 else 0
  let B : Matrix (J × (G × D)) (J × G) O :=
    Matrix.of fun y x ↦ if y = (x.1,label x) then 1 else 0
  refine ⟨A,B,?_⟩
  funext j
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_eq_single (y.1,label y)]
  · have hb : B (y.1,label y) y = 1 := by simp [B]
    rw [hb,mul_one,Matrix.mul_apply,Fintype.sum_prod_type]
    have hcollapse (i : I) :
        (∑ z, A x (i,z) * wire (G × D) (copy V) j (i,z) (y.1,label y)) =
          A x (i,label y) * copy V j i y.1 := by
      simp [wire,mul_ite]
    simp_rw [hcollapse]
    by_cases hy : y.1 = j
    · have hx (h : label y = label x) : y.2 = x.2 := congrArg Prod.fst h
      by_cases h : label y = label x
      · have eq : (∑ i, A x (i,label y) * copy V j i y.1) = U x.2 x.1 j := by
          rw [← hl,Matrix.mul_apply]
          exact sum_congr rfl fun i _ ↦ by
            rw [show A x (i,label y) = L x.2 x.1 i from ite_eq_left h]
            simp [copy,hy]
        rw [eq]
        by_cases e : x.1 = j
        · simp [blocks,leftDiag,e,hy,hx h]
        have off : U x.2 x.1 j = 0 := by
          by_contra hh
          refine e (hk _ _ _ ?_ hh)
          have hn : k y.2 y.1 = k x.2 x.1 := congrArg Prod.snd h
          simpa only [hx h,hy] using hn.symm
        simp [blocks,e,off]
      have hx' : ¬ (x.1 = j ∧ y.2 = x.2) := by
        rintro ⟨ex,ey⟩
        exact h (by simp [label,ex,ey,hy])
      by_cases e : x.1 = j
      · have ne : y.2 ≠ x.2 := fun ey ↦ hx' ⟨e,ey⟩
        simp [A,h,blocks,leftDiag,e,ne]
      simp [A,h,blocks,e]
    simp [blocks,copy,hy]
  intro z hz
  simp [B,hz]

variable {g : Integral O} {π : O}

theorem Laws.extract_bound (p : Laws g π) (V : Matrix I J O)
    (U : G → Matrix J J O) (L : G → Matrix J I O) (k : G → J → D)
    (hl : ∀ z, L z * V = U z)
    (hk : ∀ z i j, k z i = k z j → U z i j ≠ 0 → i = j) :
    (∑ j, Real.sqrt (∑ z, g.val (U z j j)))^2 ≤
      p.val (copy V) * (Fintype.card G * (Fintype.card D : ℝ)) := by
  obtain ⟨A,B,he⟩ := extract V U L k hl hk
  have h := p.maps (wire (G × D) (copy V)) A B
  rw [he,p.wire_price,Fintype.card_prod,Nat.cast_mul] at h
  rw [← p.diagonal_price (fun j z ↦ U z j j), Real.sq_sqrt (p.nonneg _)]
  exact h

end DegreeInvariants.Diagonal
