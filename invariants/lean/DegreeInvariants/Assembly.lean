module

public import DegreeInvariants.Placed
public import DegreeInvariants.ThreeSites
public import DegreeInvariants.PrimeRecovery

/-!
# Recovery for the whole evaluation tensor

Start with a single matrix V. Integral changes of function basis exhibit
a block matrix W whose columns are the evaluations at the conjugates in
each geometric center. The input includes this decomposition of the
normalized order, but no elementary divisors. The measured tensor is
the diagonal action copy V, before any change of basis.
-/

@[expose] public section
noncomputable section
open Classical
namespace DegreeInvariants.Three

variable {O : Type} [CommRing O] {π : O} {step : ℚ}

private theorem unchanged {J : Type} [Fintype J] {r : ℝ}
    (p : Placed O π r) {V W : Matrix J J O}
    (L M : Matrix J J O) (left : W = L * V) (back : V = M * W) :
    p.val (copy V) = p.val (copy W) := by
  apply le_antisymm
  · have h := p.maps (copy W) M (1 : Matrix J J O)
    rwa [copy_left, ← back] at h
  · have h := p.maps (copy V) L (1 : Matrix J J O)
    rwa [copy_left, ← left] at h

private theorem one_block {s : ℝ} [IsDomain O] {k G : Type} [Field k] [Group G] [Fintype G]
    {n : ℕ} [MulAction G (Fin n)] (B : Branch n O k G)
    (p : Placed O π (Real.exp (-2 * s * (step : ℝ)))) (eq : B.π = π) (norm : B.step = step) :
    Real.sqrt (p.val (copy (vandermonde B.θ))) = scoreAt s B.contacts.orders := by
  subst π step
  exact observed_score (B.observed p.rules)

/-- The hypotheses are a normalized integral block presentation and the
specified instances of the placed axioms. A reading records the actual
exponential value of the full tensor and the branch contact profiles. -/
inductive Reading (s : ℝ) : Multiset Contacts → ℝ → Prop where
  | of_matrix (O k G J L : Type) [CommRing O] [IsDomain O] [Field k] [Group G]
      [Fintype G] [Fintype J] [Fintype L] (n : L → ℕ) [∀ i, MulAction G (Fin (n i))]
      (B : ∀ i, Branch (n i) O k G) (π : O) (step : ℚ)
      (eq : ∀ i, (B i).π = π) (norm : ∀ i, (B i).step = step)
      (p : Placed O π (Real.exp (-2 * s * (step : ℝ))))
      (V W T P : Matrix J J O) (left : W = T * V) (back : V = P * W)
      (e : (Σ i, Fin (n i)) ≃ J)
      (onBlock : ∀ i x y, W (e ⟨i,x⟩) (e ⟨i,y⟩) = (B i).θ y ^ x.val)
      (offBlock : ∀ i j, i ≠ j → ∀ x y, W (e ⟨i,x⟩) (e ⟨j,y⟩) = 0) :
      Reading s (Finset.univ.val.map fun i => (B i).contacts) (Real.sqrt (p.val (copy V)))

theorem reading_value {s : ℝ} {C : Multiset Contacts} {x : ℝ} (read : Reading s C x) :
    x = midpointAt s (C.map Contacts.orders) := by
  cases read with
  | of_matrix O k G J L n B π step eq norm p V W T P left back e onBlock offBlock =>
    rw [unchanged p T P left back,
      p.disjoint W (fun i => vandermonde (B i).θ) e onBlock offBlock]
    simp_rw [fun i => one_block (B i) p (eq i) (norm i)]
    unfold midpointAt
    rw [Multiset.map_map,Multiset.map_map]
    rfl

/-- One exact scalar recovers the multiset of contact profiles, even
when the two valuations, groups, sizes, indices and rings differ.
Branch.representative identifies each profile with all pair depths
after a relabeling. -/
theorem three_site_recovery {C D : Multiset Contacts} {x y : ℝ}
    (a : Reading 1 C x) (b : Reading 1 D y) :
    x = y ↔ C = D := by
  rw [reading_value a,reading_value b]
  exact Contacts.contact_recovery.eq_iff

private theorem total (C : Multiset Contacts) :
    totalSize (C.map Contacts.orders) = (C.map Contacts.size).sum := by
  rw [totalSize,Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun c _ => c.size_orders)

/-- At the usual prime scale use the same normalized base and a
bound N on both total degrees. Only finitely many primes allow
a collision under that degree bound. -/
theorem prime_three_site_recovery {C D : Multiset Contacts} {x y : ℝ} {p e N : ℕ}
    (hp : p.Prime) (he : 0 < e) (large : (2*N) ^ (2^N) < p)
    (a : Reading (Real.log p / e) C x) (b : Reading (Real.log p / e) D y)
    (csize : (C.map Contacts.size).sum ≤ N) (dsize : (D.map Contacts.size).sum ≤ N) :
    x = y ↔ C = D := by
  rw [reading_value a,reading_value b,
    prime_recovery hp he large ((total C).trans_le csize) ((total D).trans_le dsize)]
  exact (Multiset.map_injective Contacts.orders_injective).eq_iff

end DegreeInvariants.Three
