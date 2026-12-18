module

public import DegreeInvariants.Wire

@[expose] public section

/-!
# Threshold spaces in tensor powers

We work with an integral matrix in Smith row coordinates. The field k is
the residue field. The two conditions in FilteredRows say that U has full
row rank modulo the maximal ideal and each row translated by a column
permutation is in the span of the translated rows of no greater weight.
The direction chosen for the permutation is immaterial since it is invertible.
-/

noncomputable section
open Classical Module
namespace DegreeInvariants.Three

variable {O k I J G : Type} [CommRing O] [Field k]

def weight {n : ℕ} (h : I → ℕ) (u : Fin n → I) : ℕ := ∑ l, h (u l)

def power (V : Matrix I J O) (n : ℕ) : Matrix (Fin n → I) (Fin n → J) O :=
  Matrix.of fun u y => ∏ l, V (u l) (y l)

abbrev Low (h : I → ℕ) (n b : ℕ) := {u : Fin n → I // weight h u ≤ b}

def low (V : Matrix I J O) (h : I → ℕ) (n b : ℕ) :
    Matrix (Low h n b) (Fin n → J) O := (power V n).submatrix Subtype.val id

section
variable {D : Type} [Fintype D] [Fintype J]

/-- A full row rank matrix has a nonzero square minor using all rows. -/
private theorem pivot (M : Matrix D J k) (hs : Function.Surjective M.mulVec) :
    ∃ p : D → J, (M.submatrix id p).det ≠ 0 := by
  have top : Submodule.span k (Set.range M.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hs
  obtain ⟨T,a,ha,hspan,hli⟩ := exists_linearIndependent' k M.col
  let _ : Fintype T := Fintype.ofInjective a ha
  let b : Basis T k (D → k) := Basis.mk hli (hspan.trans top).ge
  have hcard : Fintype.card D = Fintype.card T :=
    (finrank_pi k).symm.trans (finrank_eq_card_basis b)
  let e := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, Matrix.nonsingular_iff_det_ne_zero.mp ?_⟩
  exact Matrix.Nonsingular.of_linearIndependent_col (hli.comp e e.injective)

/-- Invariance of the residue row space makes the same pivot usable on
all translates. The coefficient ring only has to lift nonzero residues to units. -/
private theorem translated_minors (G : Type) [Group G] [MulAction G J]
    (red : O →+* k) (liftUnits : ∀ a, red a ≠ 0 → IsUnit a)
    (U : Matrix D J O) (hs : Function.Surjective (U.map red).mulVec)
    (tr : ∀ g : G, ∀ i : D, ∃ l : D → k, ∀ j,
      red (U i j) = ∑ v, l v * red (U v (g • j))) :
    ∃ p : D → J, ∀ g : G, IsUnit (U.submatrix id (fun d => g • p d)).det := by
  obtain ⟨p,hp⟩ := pivot _ hs
  refine ⟨p,fun g => ?_⟩
  choose l hl using tr g
  let L : Matrix D D k := Matrix.of l
  let B := U.submatrix id (fun d => g • p d)
  have e : (U.map red).submatrix id p = L * (red.mapMatrix B) := by
    ext i j
    exact hl i (p j)
  apply liftUnits
  intro hz
  rw [RingHom.map_det] at hz
  apply hp
  rw [e, Matrix.det_mul, show (red.mapMatrix B).det = 0 from hz, mul_zero]

end

variable [Fintype I] [Fintype J]

/-- The one-copy symmetry hypothesis. -/
structure FilteredRows (G : Type) [Group G] [MulAction G J]
    (red : O →+* k) (U : Matrix I J O) (h : I → ℕ) : Prop where
  onto : Function.Surjective (U.map red).mulVec
  closed : ∀ g : G, ∀ i, ∃ c : I → k,
    (∀ v, h i < h v → c v = 0) ∧
    ∀ j, red (U i j) = ∑ v, c v * red (U v (g • j))

omit [Fintype I] in
private theorem prod_deltas {n : ℕ} (x y : Fin n → I) :
    (∏ l, (if x l = y l then (1 : k) else 0)) = if x = y then 1 else 0 := by
  by_cases he : x = y
  · subst y; simp
  · have h : ∃ i, x i ≠ y i := Function.ne_iff.mp he
    obtain ⟨i,hi⟩ := h
    rw [ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Tensoring a residue right inverse and selecting the low rows. -/
private theorem low_onto {red : O →+* k} {U : Matrix I J O}
    (full : Function.Surjective (U.map red).mulVec) (h : I → ℕ) (n b : ℕ) :
    Function.Surjective ((low U h n b).map red).mulVec := by
  obtain ⟨V,hV⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp full
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨(power V n).submatrix id Subtype.val, ?_⟩
  ext x y
  have hxy : ∀ l, (∑ j, red (U (x.val l) j) * V j (y.val l)) =
      if x.val l = y.val l then 1 else 0 := by
    intro l
    have e := congrArg (fun A : Matrix I I k => A (x.val l) (y.val l)) hV
    simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] using e
  calc
    _ = ∑ j : Fin n → J, ∏ l, red (U (x.val l) (j l)) * V (j l) (y.val l) := by
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, low,
        power, id_eq, Matrix.of_apply, map_prod, Finset.prod_mul_distrib]
    _ = ∏ l, ∑ j, red (U (x.val l) j) * V j (y.val l) :=
        (Fintype.prod_sum (κ := fun _ : Fin n => J)
          (fun l j => red (U (x.val l) j) * V j (y.val l))).symm
    _ = _ := by
      simp_rw [hxy]
      rw [prod_deltas, Matrix.one_apply]
      simp only [Subtype.val_inj]

/-- The action on any low row of the power only needs low rows of that power. -/
private theorem low_closed [Group G] [MulAction G J] {red : O →+* k}
    {U : Matrix I J O} {h : I → ℕ} (f : FilteredRows G red U h)
    (n b : ℕ) (g : Fin n → G) (x : Low h n b) :
    ∃ c : Low h n b → k, ∀ y, red (low U h n b x y) =
        ∑ v, c v * red (low U h n b v (g • y)) := by
  choose a ha hb using fun l => f.closed (g l) (x.val l)
  let C (v : Fin n → I) := ∏ l, a l (v l)
  have zero (v : Fin n → I) (hbad : ¬ weight h v ≤ b) : C v = 0 := by
    have hex : ∃ l, h (x.val l) < h (v l) := by
      by_contra! hn
      exact hbad ((Finset.sum_le_sum (fun i _ => hn i)).trans x.property)
    obtain ⟨l,hl⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ha l _ hl)
  refine ⟨fun v => C v.val, fun y => ?_⟩
  calc
    _ = ∏ l, ∑ i, a l i * red (U i (g l • y l)) := by
      simp only [low, Matrix.submatrix_apply, id_eq, power, Matrix.of_apply, map_prod, hb]
    _ = ∑ v : Fin n → I, C v * red (power U n v (g • y)) := by
      rw [Fintype.prod_sum (κ := fun _ : Fin n => I)
        (fun l i => a l i * red (U i (g l • y l)))]
      simp only [Finset.prod_mul_distrib, C, power, Matrix.of_apply, map_prod]
      rfl
    _ = _ := by
      symm
      apply Fintype.sum_of_injective (fun v : Low h n b => v.val) Subtype.val_injective
      · intro v hv
        rw [zero v (fun he => hv ⟨⟨v,he⟩,rfl⟩), zero_mul]
      · intro v
        rfl

omit [Fintype J] in
/-- Clear the different row orders at a threshold using integral scalars. -/
private theorem threshold_scale (π : O) (h : I → ℕ) (U : Matrix I J O) (n b : ℕ) :
    ∃ A : Matrix (Low h n b) (Fin n → I) O,
    A * power (scale (fun i => π ^ h i) U) n = π ^ b • low U h n b := by
  let A : Matrix (Low h n b) (Fin n → I) O :=
    Matrix.of fun u v => if v = u.val then π ^ (b - weight h u.val) else 0
  refine ⟨A, ?_⟩
  ext u y
  rw [Matrix.mul_apply, Fintype.sum_eq_single u.val]
  · simp only [A, power, scale, Matrix.of_apply, ite_true, Finset.prod_mul_distrib,
      Matrix.smul_apply, low, Matrix.submatrix_apply, id_eq, smul_eq_mul]
    rw [Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add]
    rw [show b - weight h u.val + ∑ l, h (u.val l) = b from Nat.sub_add_cancel u.property]
  · intro v hv
    simp [A,hv]

omit [Fintype J] in
private theorem decoders_of_minors {D : Type} [Fintype D]
    [Group G] [MulAction G J] (V : Matrix I J O) (A : Matrix D I O) (T : Matrix D J O)
    (c : O) (p : D → J) (hA : A * V = c • T)
    (hm : ∀ g : G, IsUnit (T.submatrix id (fun d => g • p d)).det) :
    ∃ L : G → D → I → O, Decodes V p c L := by
  let B (g : G) := T.submatrix id (fun d => g • p d)
  refine ⟨fun g d i => ((B g)⁻¹ * A) d i,?_⟩
  intro g u v
  change (((B g)⁻¹ * A) * V) u (g • p v) = _
  rw [Matrix.mul_assoc, hA, Matrix.mul_apply]
  have hid := congrArg (fun W : Matrix D D O => W u v)
    (Matrix.nonsing_inv_mul (B g) (hm g))
  have he : ∑ j, (B g)⁻¹ u j * T j (g • p v) =
      if u = v then 1 else 0 := by
    exact hid.trans Matrix.one_apply
  calc
    _ = c * ∑ j, (B g)⁻¹ u j * T j (g • p v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [he]; split <;> simp

/-- Build the integral decoders for *each* tensor power and threshold from
just the hypotheses on the original rows. -/
theorem threshold_decoders [Group G] [MulAction G J] {red : O →+* k}
    {U : Matrix I J O} {h : I → ℕ} (f : FilteredRows G red U h)
    (liftUnits : ∀ a, red a ≠ 0 → IsUnit a) (π : O) (n b : ℕ) :
    ∃ (p : Low h n b → (Fin n → J))
      (L : (Fin n → G) → Low h n b → (Fin n → I) → O),
      Decodes (power (scale (fun i => π ^ h i) U) n) p (π ^ b) L := by
  obtain ⟨p,hm⟩ := translated_minors (Fin n → G) red liftUnits (low U h n b)
    (low_onto f.onto h n b) (low_closed f n b)
  obtain ⟨A,hA⟩ := threshold_scale π h U n b
  exact ⟨p, decoders_of_minors _ A _ _ p hA hm⟩

end DegreeInvariants.Three
