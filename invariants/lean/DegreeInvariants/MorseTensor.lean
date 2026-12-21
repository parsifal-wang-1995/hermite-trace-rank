module

public import DegreeInvariants.MorseSidon

/-!
# A scalar inverse for the covariance response

The input is the midpoint formula for the direct sum of one matrix per
sheet. Each matrix has an affine unit and the coordinatewise product
of the sample and that covariance. The three-site laws give the sum
of the square roots of the individual Smith sums.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal Gap

variable {n : ℕ} {r s : Finset (Fin n) → ℕ} (S : Finset (Fin n))

def blockValue (q : ℝ) (p : Fin n → Fin n) : ℝ :=
  Real.sqrt (1 + ∑ i ∈ S, q^(weight i + weight (p i)))

def observe (r : Finset (Fin n) → ℕ) : ℝ :=
  ((sheets r univ).map (blockValue S (Real.exp (-2)))).sum

def midpoint (r : Finset (Fin n) → ℕ) : ℝ := observe univ r

theorem marked_profile (q : ℝ) (p : Fin n → Fin n) :
    profile q (encode S p) = 1 + ∑ i ∈ S, q^(weight i + weight (p i)) := by
  rw [profile]
  congr 1
  have h (k : Fin (2*base n)) : (encode S p k : ℝ) * q^(k : ℕ) =
      ∑ i ∈ S, if bin i (p i) = k then q^(k : ℕ) else 0 := by
    unfold encode
    rw [Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun i _ ↦ by split <;> simp
  simp_rw [h]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [sum_ite_eq,ite_eq_left (mem_univ _),location,pow_add]

theorem scale_block (q : ℝ) (p : Fin n → Fin n) :
    price q (encode S p) = Real.sqrt ((1+S.card : ℕ) : ℝ) * blockValue S q p := by
  rw [price,encode_size,Real.sqrt_mul (Nat.cast_nonneg _),marked_profile,blockValue]

theorem normalized (r : Finset (Fin n) → ℕ) :
    reading (Real.exp (-2)) ((sheets r univ).map (encode S)) =
      Real.sqrt ((1+S.card : ℕ) : ℝ) * observe S r := by
  rw [reading,Multiset.map_map,observe,← Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun p _ ↦ scale_block _ _ p)

/-- Pad unobserved entries with their own labels. -/
def restrict (p : Fin n → Fin n) (i : Fin n) := if i ∈ S then p i else i

open Classical in
def unpack (v : ListOfOrders (2*base n)) : Fin n → Fin n :=
  if h : ∃ p : Fin n → Fin n, (∀ i, p i ≤ i) ∧ encode S p = v then restrict S h.choose else id

theorem unpack_ok {p : Fin n → Fin n} (hp : p ∈ sheets r univ) :
    unpack S (encode S p) = restrict S p := by
  have h : ∀ i, p i ≤ i := fun i ↦ (leader hp i (mem_univ _)).2
  have hv : ∃ a, (∀ i, a i ≤ i) ∧ encode S a = encode S p := ⟨p,h,rfl⟩
  rw [unpack,dite_eq_left hv]
  funext i
  by_cases hi : i ∈ S
  · simp only [restrict,ite_eq_left hi,decode hv.choose_spec.1 h hv.choose_spec.2 i hi]
  simp only [restrict,ite_eq_right hi]

theorem unpack_all (r : Finset (Fin n) → ℕ) :
    ((sheets r univ).map (encode S)).map (unpack S) = (sheets r univ).map (restrict S) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun _ h ↦ unpack_ok _ h

theorem local_law :
    observe S r = observe S s ↔
      (sheets r univ).map (restrict S) = (sheets s univ).map (restrict S) := by
  constructor
  · intro h
    have hd : 0 < 2 * base n := by unfold base; omega
    have hM := gap_midpoint hd (a₁ := (sheets r univ).map (encode S))
      (a₂ := (sheets s univ).map (encode S)) (by rw [normalized,normalized,h])
    rw [← unpack_all,← unpack_all,hM]
  have re (r : Finset (Fin n) → ℕ) :
      observe S r = (((sheets r univ).map (restrict S)).map
        (blockValue S (Real.exp (-2)))).sum := by
    rw [observe,Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ ↦ ?_)
    rw [Function.comp_apply,blockValue,blockValue]
    congr 2
    exact sum_congr rfl fun i hi ↦ by simp only [restrict,ite_eq_left hi]
  intro h
  rw [re,re,h]

theorem measured (h : midpoint r = midpoint s) : sheets r univ = sheets s univ := by
  have e := (local_law univ).mp h
  have i : restrict (univ : Finset (Fin n)) = id := by funext p i; simp [restrict]
  rwa [i,Multiset.map_id,Multiset.map_id] at e

/-- The midpoint on one ordered experiment determines the labelled
rank function without an oracle for restrictions. -/
theorem inverse (hr : RankAxioms r) (hl : Loopless r) (hs : RankAxioms s) (ht : Loopless s) :
    midpoint r = midpoint s ↔ r = s := by
  constructor
  · exact fun h ↦ (whole hr hl hs ht).mp (measured h)
  rintro rfl
  rfl

end DegreeInvariants.Morse
