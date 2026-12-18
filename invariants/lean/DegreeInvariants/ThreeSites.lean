module

public import DegreeInvariants.Branch
public import DegreeInvariants.Evaluation

/-!
# Three-site recovery from transitive blocks of integral conjugates

The proof constructs the integral Newton matrices from the differences,
uses inertia and the restriction inequalities, and separates the blocks
at the midpoint. The input does not include Smith orders, a residue
labeling, or a denominator for the normalized valuations.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants

/-- Off the diagonal this is the normalized depth in the recovered
representative. The diagonal is irrelevant to the cluster partitions. -/
def Contacts.pairDepth (c : Contacts) (i k : Fin c.size) : ℚ :=
  ∑ m ∈ Finset.range c.size,
    if i.val % (m+1) = k.val % (m+1) then c.jump m else 0

namespace Three

variable {O k G : Type} [CommRing O] [IsDomain O] [Field k] [Group G] {n : ℕ}
  [MulAction G (Fin n)] (B : Branch n O k G)

theorem Branch.representative :
    ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, i ≠ j →
      B.contacts.pairDepth i j = B.ticks (e j) (e i) * B.step := by
  obtain ⟨e,h⟩ := B.depth_labels
  refine ⟨e,fun i j ne => ?_⟩
  rw [← h i j ne,depth,Nat.cast_sum,Finset.sum_mul]

  refine Finset.sum_congr rfl fun m _ => ?_
  change (if i.val % (m+1) = j.val % (m+1) then (B.jumps m:ℚ) * B.step else 0) = _
  split <;> simp

/-- Put the columns back into the original sheet order before using
the tensor. This is a simultaneous reindexing of the two sheet legs. -/
theorem Branch.presentation :
    ∃ U Q T P : Matrix (Fin n) (Fin n) O, U * Q = 1 ∧
      scale (fun i => B.π ^ newtonOrder n B.jumps i.val) U = T * vandermonde B.θ ∧
      vandermonde B.θ = P * scale (fun i => B.π ^ newtonOrder n B.jumps i.val) U := by
  obtain ⟨e,l⟩ := B.labels
  obtain ⟨U,Q,T,P,right,row,back⟩ := newton_rows l
  refine ⟨U.submatrix id e.symm,Q.submatrix e.symm id,T,P,?_,?_,?_⟩
  · rw [Matrix.submatrix_mul_equiv,right,Matrix.submatrix_id_id]
  · ext i j
    have h := congrArg (fun A => A i (e.symm j)) row
    simpa [Matrix.mul_apply,scale,vandermonde] using h
  · ext i j
    have h := congrArg (fun A => A i (e.symm j)) back
    simpa [Matrix.mul_apply,scale,vandermonde] using h

variable [Fintype G]

/-- An actual measured block under the three-site restriction rules.
The square root converts the normalized price back to exp(Π). -/
theorem Branch.observed {s : ℝ} (p : Rules O B.π (Real.exp (-2 * s * (B.step : ℝ))) 1) :
    Observed s B.contacts (Real.sqrt (p.val (copy (vandermonde B.θ)))) := by
  obtain ⟨U,Q,T,P,right,row,back⟩ := B.presentation
  let : MulAction G (Fin B.contacts.size) := inferInstanceAs (MulAction G (Fin n))
  refine Observed.evaluated O k G B.π B.red B.nz B.zero B.lift
    (fun i => newtonOrder n B.jumps i.val) B.step B.stepPos
    (terms_eq_order B.contacts B.jumps (fun _ => rfl)) (vandermonde B.θ) U Q T P
    right row back B.σ B.fixed B.uniform ?_ B.trans p
  intro g i j
  change B.σ g (B.θ j ^ i.val) = B.θ (g • j) ^ i.val
  exact (map_pow (B.σ g) (B.θ j) i.val).trans (congrArg (· ^ i.val) (B.perm g j))

/-- Blocks may have different sizes, splitting rings, steps and groups.
Each block is expressed in its integral power basis. -/
inductive Measurement where
  | block (n : ℕ) (O k G : Type) [CommRing O] [IsDomain O] [Field k] [Group G] [Fintype G]
      [MulAction G (Fin n)] (B : Branch n O k G)
      (p : Rules O B.π (Real.exp (-2 * 1 * (B.step : ℝ))) 1)

namespace Measurement

def contacts (x : Measurement) : Contacts := by
  cases x with
  | block _ _ _ _ B _ => exact B.contacts

def value (x : Measurement) : ℝ := by
  cases x with
  | block _ _ _ _ B p => exact Real.sqrt (p.val (copy (vandermonde B.θ)))

theorem value_eq (x : Measurement) : x.value = score x.contacts.orders := by
  cases x with
  | block _ _ _ _ B p => exact observed_score (B.observed p)

theorem summed (X : Multiset Measurement) :
    (X.map value).sum = midpoint ((X.map contacts).map Contacts.orders) := by
  unfold midpoint
  rw [Multiset.map_map,Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => x.value_eq)

end Measurement

/-- Theorem 4 under the explicit integral block and price hypotheses.
Width-one direct sums add the exponential values. Equality of the two
sums detects the entire multiset, including arbitrary repetitions. -/
theorem recover_blocks (X Y : Multiset Measurement) :
    (X.map Measurement.value).sum = (Y.map Measurement.value).sum ↔
      X.map Measurement.contacts = Y.map Measurement.contacts := by
  rw [Measurement.summed,Measurement.summed]
  exact Contacts.contact_recovery.eq_iff

end Three
end DegreeInvariants
