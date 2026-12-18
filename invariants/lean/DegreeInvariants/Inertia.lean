module

public import DegreeInvariants.Threshold

@[expose] public section

/-!
# Why inertia symmetries preserve the filtered rows

V is the evaluation matrix with embeddings as columns. W = T V is a
Smith row form: Wᵢⱼ = π^(h i) Uᵢⱼ with U admitting an integral right
inverse. A ring action permutes the columns of V and fixes the residue
field. The argument does not require the group order to be a unit.
-/

noncomputable section
open Classical
namespace DegreeInvariants.Three

variable {O k I J G : Type} [CommRing O] [IsDomain O] [Field k]
  [Fintype I] [DecidableEq I] [Fintype J] [Group G] [MulAction G J]

/-- Divide the row relation by a row weight in the fraction field, but
construct its coefficients inside O using a right inverse instead. -/
private theorem lower_rows {red : O →+* k} {π : O} (nz : π ≠ 0) (zero : red π = 0)
    (U : Matrix I J O) (h : I → ℕ) {Q : Matrix J I O} (right : U * Q = 1)
    (g : G) (i : I) (v : J → O) (c : I → O)
    (res : ∀ j, red (v j) = red (U i j))
    (rel : ∀ j, π ^ h i * v j = ∑ l, c l * π ^ h l * U l (g • j)) :
    ∃ a : I → k, (∀ l, h i < h l → a l = 0) ∧
      ∀ j, red (U i j) = ∑ l, a l * red (U l (g • j)) := by
  let b (l : I) := ∑ j, v j * Q (g • j) l
  have inv (l m : I) : (∑ j, U l (g • j) * Q (g • j) m) =
      if l = m then 1 else 0 := by
    calc
      _ = ∑ j, U l j * Q j m :=
        Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)
      _ = _ := (congrArg (fun Z : Matrix I I O => Z l m) right).trans Matrix.one_apply
  have mul (l : I) : π ^ h i * b l = c l * π ^ h l := by
    calc
      _ = ∑ j, ∑ m, c m * π ^ h m * U m (g • j) * Q (g • j) l := by
        simp only [b, Finset.mul_sum, ← mul_assoc, rel, Finset.sum_mul]
      _ = ∑ m, c m * π ^ h m * ∑ j, U m (g • j) * Q (g • j) l := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, mul_assoc]
      _ = _ := by simp [inv]
  refine ⟨fun l => red (b l),?_,?_⟩
  · intro l above
    have hb : b l = c l * π ^ (h l - h i) := by
      apply mul_left_cancel₀ (pow_ne_zero (h i) nz)
      rw [mul, mul_left_comm, ← pow_add, Nat.add_sub_of_le above.le]
    simp [hb,zero,zero_pow (Nat.sub_ne_zero_of_lt above)]
  · intro j
    have e : v j = ∑ l, b l * U l (g • j) := by
      apply mul_left_cancel₀ (pow_ne_zero (h i) nz)
      simp only [rel, Finset.mul_sum, ← mul_assoc, mul]
    rw [← res, e, map_sum]
    simp only [map_mul]

/-- Passing from a permuted evaluation matrix to a row-reduced basis.
Here P and T record the two changes of integral row coordinates. -/
theorem inertia_filtered (red : O →+* k) {π : O} (nz : π ≠ 0) (zero : red π = 0)
    (h : I → ℕ) (V U : Matrix I J O) {Q : Matrix J I O} (right : U * Q = 1)
    (T P : Matrix I I O)
    (row : scale (fun i => π ^ h i) U = T * V)
    (back : V = P * scale (fun i => π ^ h i) U)
    (σ : G → O →+* O) (fixed : ∀ g x, red (σ g x) = red x)
    (uniform : ∀ g, ∃ d, d * σ g π = π)
    (perm : ∀ g i j, σ g (V i j) = V i (g • j)) : FilteredRows G red U h := by
  constructor
  · apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    exact ⟨Q.map red, by
      ext i j
      have eq := congrArg (fun M : Matrix I I O => red (M i j)) right
      simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul,
        Matrix.one_apply, apply_ite red, map_one, map_zero] using eq⟩
  · intro g i
    obtain ⟨d,hd⟩ := uniform g
    let S := (σ g).mapMatrix T * P
    refine lower_rows nz zero U h right g i (fun j => σ g (U i j))
      (fun m => d ^ h i * S i m) (fun j => fixed _ _) ?_
    intro j
    let W := scale (fun i => π ^ h i) U
    have e : σ g (W i j) = (S * W) i (g • j) := by
      have sw : S * W = (σ g).mapMatrix T * V := by
        dsimp only [S]
        rw [Matrix.mul_assoc, show P * W = V from back.symm]
      rw [sw, show W = T * V from row, Matrix.mul_apply, Matrix.mul_apply, map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul,perm]
      rfl
    calc
      _ = d ^ h i * σ g (W i j) := by
        simp only [W, scale, Matrix.of_apply, map_mul, map_pow, ← mul_assoc, ← mul_pow, hd]
      _ = _ := by
        rw [e, Matrix.mul_apply, Finset.mul_sum]
        simp only [W, scale, Matrix.of_apply, mul_assoc]

end DegreeInvariants.Three
