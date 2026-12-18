module

public import DegreeInvariants.Contacts
public import DegreeInvariants.Price
public import DegreeInvariants.Inertia

@[expose] public section

/-!
# Three-site recovery from normalized block data

For each center the inputs are a numerical value of the uniformizer, the
ring and residue field, a Smith row presentation of the evaluation matrix,
the inertia action, the contact formula for its orders and a specialization
of the three-site rules. We allow different fields and different block sizes
in a single comparison.

No existence of a valuation, a normalization, invariant factors, an inertia
group, or a placed functional is inferred from a polynomial in this file.
-/

noncomputable section
open Classical
namespace DegreeInvariants.Three

theorem copy_left {O I J : Type} [CommRing O] [Fintype I] [Fintype J] [DecidableEq J]
    (L : Matrix I I O) (V : Matrix I J O) :
    (fun j => L * copy V j * (1 : Matrix J J O)) = copy (L * V) := by
  funext j
  ext i k
  rw [Matrix.mul_one]
  by_cases e : k = j
  · subst k; simp [Matrix.mul_apply, copy]
  · simp [Matrix.mul_apply, copy, e]

/-- A block supplied in the form of pages 2-7. The output is the exponential
of the placed value, since the normalized price at a=1/2 is its square. -/
inductive Observed (s : ℝ) (c : Contacts) : ℝ → Prop where
  | evaluated (O k G : Type) [CommRing O] [IsDomain O] [Field k]
      [Group G] [Fintype G] [MulAction G (Fin c.size)]
      (π : O) (red : O →+* k) (nonzero : π ≠ 0) (zero : red π = 0)
      (lift : ∀ x, red x ≠ 0 → IsUnit x)
      (h : Fin c.size → ℕ) (step : ℚ) (stepPos : 0 < step)
      (ord : ∀ i, c.terms i = h i * step)
      (V U Q T P : Matrix (Fin c.size) (Fin c.size) O)
      (right : U * Q = 1)
      (row : scale (fun i => π ^ h i) U = T * V)
      (back : V = P * scale (fun i => π ^ h i) U)
      (σ : G → O →+* O) (fixed : ∀ g x, red (σ g x) = red x)
      (uniform : ∀ g, ∃ d, d * σ g π = π)
      (perm : ∀ g i j, σ g (V i j) = V i (g • j))
      (trans : ∀ x y : Fin c.size, ∃ g : G, g • x = y)
      (p : Rules O π (Real.exp (-2 * s * (step : ℝ))) 1) :
      Observed s c (Real.sqrt (p.val (copy V)))

theorem observed_score {s : ℝ} {c : Contacts} {x : ℝ} (obs : Observed s c x) :
    x = scoreAt s c.orders := by
  cases obs with
  | evaluated O k G π red nz hz lift h step stepPos ord V U Q T P right row back σ fixed
        uniform perm trans p =>
    let _ : Nonempty (Fin c.size) := ⟨⟨0,c.pos⟩⟩
    have f := inertia_filtered red nz hz h V U (Q := Q) right T P row back σ fixed uniform perm
    let W := scale (fun i => π ^ h i) U
    have eprice : p.val (copy V) = p.val (copy W) := by
      apply le_antisymm
      · have := p.maps (copy W) P (1 : Matrix (Fin c.size) (Fin c.size) O)
        rwa [copy_left, show P * W = V from back.symm] at this
      · have := p.maps (copy V) T (1 : Matrix (Fin c.size) (Fin c.size) O)
        rwa [copy_left, ← row] at this
    have calcPrice := block_price p (Real.exp_pos _).le trans lift f
    rw [eprice, calcPrice, Real.rpow_one, Fintype.card_fin]
    unfold scoreAt
    rw [c.size_orders]
    congr 2
    dsimp only [Contacts.orders]
    rw [Finset.sum_image c.increasing.injective.injOn]
    apply Finset.sum_congr rfl
    intro i _
    rw [ord, ← Real.exp_natCast_mul]
    push_cast
    congr 1
    ring

/-- Direct sums at width one add exponentials, including repeated blocks.
Consequently the sum of observed block values determines all contact codes. -/
theorem recover_from_evaluations (A B : Multiset (Contacts × ℝ))
    (ha : ∀ p ∈ A, Observed 1 p.1 p.2) (hb : ∀ p ∈ B, Observed 1 p.1 p.2) :
    (A.map Prod.snd).sum = (B.map Prod.snd).sum ↔ A.map Prod.fst = B.map Prod.fst := by
  have eq (L : Multiset (Contacts × ℝ)) (h : ∀ p ∈ L, Observed 1 p.1 p.2) :
      (L.map Prod.snd).sum = midpoint ((L.map Prod.fst).map Contacts.orders) := by
    unfold midpoint
    rw [Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => observed_score (h p hp))
  rw [eq A ha, eq B hb]
  exact Contacts.contact_recovery.eq_iff

end DegreeInvariants.Three
