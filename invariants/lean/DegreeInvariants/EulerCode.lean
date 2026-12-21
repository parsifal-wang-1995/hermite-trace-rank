module

public import DegreeInvariants.SignedGap
public import DegreeInvariants.TransposeOverlap

/-!
# The finite formula for the Euler integral of one small family

One column per outcome records its membership pattern among k
zero sets. One column per observation records the layer of a flag.
An additional origin produces the common gap. The weights of the
strata are integers and may be negative.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Gap MvPolynomial Finset

abbrev Bin (I J : Type) := Finset I ⊕ (I × J)
abbrev Region (I J : Type) := Gap.Index (I → J) (Finset I)
abbrev Data (I J E : Type) := I → J → Finset E → ℤ

variable {I J E F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] {D : ℕ}

def counts (w : Region I J) : Bin I J → ℕ :=
  Sum.elim w.2 (fun p ↦ if w.1 p.1 = p.2 then 1 else 0)

def encode (pos : Bin I J ↪ Fin D) (w : Region I J) : ListOfOrders D :=
  Function.extend pos (counts w) (fun _ ↦ 0)

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem encode_injective (pos : Bin I J ↪ Fin D) : Function.Injective (encode pos) := by
  intro u v h
  have hc (i : Bin I J) : counts u i = counts v i := by
    simpa only [encode,pos.injective.extend_apply] using congrFun h (pos i)
  apply Prod.ext
  · funext i
    have ht := hc (.inr (i,v.1 i))
    simpa [counts] using ht
  apply Finsupp.ext
  exact fun i ↦ hc (.inl i)

def layer (w : Data I J E) (p : I → J) : MvPolynomial (Finset I) ℤ :=
  mix X (fun i A ↦ (w i (p i) A : MvPolynomial (Finset I) ℤ))

def value (pos : Bin I J ↪ Fin D) (w : Data I J E) := pack (encode pos) (layer w)

theorem packed_iff (hd : 0 < D) (pos : Bin I J ↪ Fin D)
    {w : Data I J E} {w' : Data I J F} :
    value pos w = value pos w' ↔ layer w = layer w' :=
  (pack_injective hd (encode_injective pos)).eq_iff

omit [Fintype J] [DecidableEq J] in
theorem lift_mix {R : Type} [CommRing R] (w : Data I J E) (p : I → J)
    (x : Finset I → R) :
    aeval x (layer w p) = mix x (fun i A ↦ (w i (p i) A : R)) := by
  simp [layer,mix,map_sum,map_prod]

theorem change_cast {R : Type} [CommRing R] (m : Two ℤ) (f : Finset E → ℤ) :
    (fun A ↦ ((change (R := ℤ) m f A : ℤ) : R)) = change (fun i j ↦ (m i j : R)) (fun A ↦ (f A : R)) := by
  funext A
  simp [change,entry]

def intersectionsAt (w : Data I J E) : Data I J E := fun i j ↦ change zeta (w i j)
def complementsAt (w : Data I J E) : Data I J E := fun i j ↦ change avoid (w i j)

omit [Fintype J] [DecidableEq J] in
/-- Integrate products of the intersection Euler characteristics in
the variables of all Venn patterns. -/
theorem layer_intersections {R : Type} [CommRing R] (w : Data I J E)
    (p : I → J) (x : Finset I → R) :
    aeval x (layer (intersectionsAt w) p) =
      aeval (change (transpose zeta) x) (layer w p) := by
  rw [lift_mix,lift_mix]
  have hz : (fun i j ↦ ((zeta i j : ℤ) : R)) = zeta := by
    funext i j; cases i <;> cases j <;> simp [zeta]
  rw [← transpose_transform]
  congr 1
  funext i
  exact (change_cast (R := R) zeta (w i (p i))).trans (by rw [hz])

omit [Fintype J] [DecidableEq J] in
theorem layer_inverse {R : Type} [CommRing R] (w : Data I J E)
    (p : I → J) (x : Finset I → R) :
    aeval (change (transpose undo) x) (layer (intersectionsAt w) p) = aeval x (layer w p) := by
  rw [layer_intersections,compose,transpose_multiply,undo_zeta,transpose_delta,unchanged]

omit [Fintype J] [DecidableEq J] in
theorem layer_complements {R : Type} [CommRing R] (w : Data I J E)
    (p : I → J) (x : Finset I → R) :
    aeval x (layer (complementsAt w) p) =
      aeval (change (transpose alternating) x) (layer (intersectionsAt w) p) := by
  rw [lift_mix,lift_mix]
  have hz : (fun i j ↦ ((zeta i j : ℤ) : R)) = zeta := by
    funext i j; cases i <;> cases j <;> simp [zeta]
  have ha : (fun i j ↦ ((avoid i j : ℤ) : R)) = avoid := by
    funext i j; cases i <;> cases j <;> simp [avoid]
  have h₁ : (fun i A ↦ (intersectionsAt w i (p i) A : R)) =
      (fun i ↦ change zeta (fun A ↦ (w i (p i) A : R))) := by
    funext i
    exact (change_cast (R := R) zeta (w i (p i))).trans (by rw [hz])
  have h₂ : (fun i A ↦ (complementsAt w i (p i) A : R)) =
      (fun i ↦ change avoid (fun A ↦ (w i (p i) A : R))) := by
    funext i
    exact (change_cast (R := R) avoid (w i (p i))).trans (by rw [ha])
  rw [h₁,h₂,complements]

end DegreeInvariants.Overlap
