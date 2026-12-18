module

public import DegreeInvariants.Face

/-!
# Initial equations in a square-zero ring

The important power h appears before the equations are added. After
removing the common power of H, all nonminimal terms disappear under a
map g with (g H)^h = 0. Later H = X - r and g keeps X fixed at r but
moves coefficients, so g H need not be zero.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open Polynomial TrivSqZeroExt

variable {R S I : Type*} [CommRing R] [CommRing S]

theorem initial [IsDomain R] {L : Type*} [Fintype L] {h : ℕ}
    {H : R} (nz : H ≠ 0) (g : R →+* S) (kill : g H ^ h = 0)
    (m : L → ℕ) (d : ℕ) (lo : ∀ j, d ≤ m j)
    (A : L → R) (e : ∑ j, H ^ (h * m j) * A j = 0) :
    ∑ j with m j = d, g (A j) = 0 := by
  have e' : ∑ j, (H ^ h) ^ (m j - d) * A j = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero d (pow_ne_zero h nz))
    rw [mul_zero, Finset.mul_sum, ← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (lo j), ← pow_mul]
  have a := congrArg g e'
  rw [map_sum, map_zero] at a
  refine Eq.trans ?_ a
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, kill]
  split
  next he => simp [he]
  next he => simp [zero_pow (Nat.sub_ne_zero_of_lt ((lo j).lt_of_ne (Ne.symm he)))]

variable [Fintype I]

/-- With P = H^p U and Q = H^q V this is the extracted exponent. -/
def height (α d p q : I → ℕ) : ℕ :=
  ∑ v, (p v * α v + q v * (d v - α v))

theorem height_cast {α d : I → ℕ} (bound : ∀ v, α v ≤ d v) (p q : I → ℕ) :
    (height α d p q : R) =
      (∑ v, (d v : R) * q v) + ∑ v, (α v : R) * ((p v:R) - q v) := by
  rw [height, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (bound v)]
  ring

theorem term_factor {P Q U V : I → R} {p q : I → ℕ} {H : R}
    (hp : ∀ i, P i = H ^ p i * U i) (hq : ∀ i, Q i = H ^ q i * V i)
    (α d : I → ℕ) :
    term α d P Q = H ^ height α d p q * term α d U V := by
  rw [term, term, height, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hp v, hq v, mul_pow, mul_pow, pow_add, pow_mul, pow_mul]
  ring

theorem term_map (g : R →+* S) (P Q : I → R) (α d : I → ℕ) (h : ℕ) :
    g (term α d P Q) ^ h =
      term α d (fun i => g (P i) ^ h) (fun i => g (Q i) ^ h) := by
  simp only [term, map_prod, map_mul, map_pow, ← Finset.prod_pow, mul_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (α v), Nat.mul_comm (d v - α v)]

namespace Data
variable {F : Type*} [Field F] {J : I → Type*} [∀ i, Fintype (J i)]
variable (D : Data F J)

/-- The torus equations with y = P/Q, cleared using D.d. -/
def cleared (w : ∀ i, J i → ℕ) (h : ℕ) (P Q : I → F[X]) : Prop :=
  ∀ i, ∑ j, C (D.c i j) * (X ^ w i j * term (D.α i j) D.d P Q) ^ h = 0

def level (w : ∀ i, J i → ℕ) (e : ℕ) (p q : I → ℕ) (i : I) (j : J i) :=
  e * w i j + height (D.α i j) D.d p q

def face (m : ∀ i, J i → ℕ) (d : I → ℕ) (i : I) :=
  Finset.univ.filter fun j => m i j = d i

omit [Fintype I] in
theorem has_face [∀ i, Nonempty (J i)] (m : ∀ i, J i → ℕ) :
    ∃ d, (∀ i j, d i ≤ m i j) ∧ ∀ i, (face m d i).Nonempty := by
  choose k _ h using fun i =>
    Finset.exists_min_image Finset.univ (m i) Finset.univ_nonempty
  refine ⟨fun i => m i (k i), fun i j => h i j (Finset.mem_univ _), fun i => ⟨k i, ?_⟩⟩
  simp [face]

variable {D} {w : ∀ i, J i → ℕ} {h : ℕ} {P Q : I → F[X]}

theorem cleared.initial_rows (sol : D.cleared w h P Q) {H Z : F[X]} {U V : I → F[X]}
    {e : ℕ} {p q d : I → ℕ} (nz : H ≠ 0)
    (hz : X = H ^ e * Z) (hp : ∀ i, P i = H ^ p i * U i)
    (hq : ∀ i, Q i = H ^ q i * V i)
    (lo : ∀ i j, d i ≤ D.level w e p q i j)
    (φ : F →+* TrivSqZeroExt F F) (g : F[X] →+* TrivSqZeroExt F F)
    (gc : ∀ x, g (C x) = φ x) (kill : g H ^ h = 0) {z : F} (gz : g Z = inl z) :
    D.lifted (face (D.level w e p q) d) (fun i j => (z ^ w i j) ^ h) φ
      (fun v => g (U v) ^ h) (fun v => g (V v) ^ h) := by
  intro i
  let A := fun j => C (D.c i j) * (Z ^ w i j * term (D.α i j) D.d U V) ^ h
  have raw : ∑ j, H ^ (h * D.level w e p q i j) * A j = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (sol i)
    intro j _
    dsimp only [A,level]
    rw [hz, term_factor hp hq, mul_pow (H ^ e), ← pow_mul, Nat.mul_comm h,
      pow_mul, pow_add]
    ring
  refine Eq.trans (Finset.sum_congr rfl ?_) (initial nz g kill _ _ (lo i) A raw)
  intro j _
  dsimp only [A]
  rw [map_mul, gc, map_pow, map_mul, map_pow, gz, mul_pow, inl_pow, inl_pow,
      term_map, mul_assoc]

end Data
end DegreeInvariants.Sheets
