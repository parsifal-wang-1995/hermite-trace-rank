module

public import DegreeInvariants.TriangularPowers

/-!
# Integer certificates for a graded evaluation matrix

The coefficient ring can be a characteristic-zero formal series
ring with the t-adic norm. Grade e multiplies a row by t^e.
Integer row identities respecting the grades lift to integral maps.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Cone
open Diagonal Three Finset

variable {O I J K : Type} [CommRing O] {g : Integral O} {t : O}

structure Half (g : Integral O) (t : O) : Prop where
  half : g.val t = 1/2
  constant : ∀ a : ℤ, a ≠ 0 → g.val (a:O) = 1

def graded (t : O) (d : I → ℕ) (A : Matrix I J ℤ) : Matrix I J O :=
  Matrix.of fun i j ↦ t^(d i) * (A i j:O)

def units (e : ℕ) : ℕ := 2^(2-e)

theorem Half.power (h : Half g t) {e : ℕ} (he : e ≤ 2) :
    g.val (t^e) = units e / (4:ℝ) := by
  rw [g.pow,h.half]
  have cases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> norm_num [units]

def respects (d : I → ℕ) (e : K → ℕ) (L : Matrix K I ℤ) :=
  ∀ i j, L i j ≠ 0 → d j ≤ e i

variable [Fintype I]
  {A : Matrix I J ℤ} {B : Matrix K J ℤ} {d : I → ℕ} {e : K → ℕ}

/-- A rational linear combination with a common nonzero integer
denominator is integral in this valuation. -/
theorem lift (h : Half g t) (L : Matrix K I ℤ) {D : ℤ} (hn : D ≠ 0)
    (hl : respects d e L) (he : ∀ i j, (L*A) i j = D * B i j) :
    ∃ U : Matrix K I O, U * graded t d A = graded t e B := by
  obtain ⟨a,ha⟩ := g.divide 1 (D:O) (by rw [g.one,h.constant D hn])
  let U := Matrix.of fun i j ↦ a * (L i j:O) * t^(e i - d j)
  refine ⟨U,?_⟩
  ext i j
  have hterm (k : I) : U i k * graded t d A k j =
      a * t^(e i) * ((L i k:O) * (A k j:O)) := by
    by_cases hk : L i k = 0
    · simp [U,graded,hk]
    simp only [U,graded,Matrix.of_apply]
    have hx : t^(e i-d k)*t^d k = t^e i := by rw [← pow_add,Nat.sub_add_cancel (hl i k hk)]
    calc
      _ = (t^(e i-d k)*t^d k)*(a*(L i k:O)*(A k j:O)) := by ring
      _ = _ := by rw [hx]; ring
  have hc := congrArg (fun b : ℤ ↦ (b:O)) (he i j)
  rw [Matrix.mul_apply] at hc
  push_cast at hc
  rw [Matrix.mul_apply]
  simp only [hterm,← Finset.mul_sum,hc]
  rw [graded, Matrix.of_apply]
  calc
    _ = (D:O) * a * (t^(e i)*(B i j:O)) := by ring
    _ = _ := by rw [← ha,one_mul]

theorem flag (h : Half g t) (L : Matrix J I ℤ) {e : J → ℕ}
    (hl : respects d e L) (z : J → ℕ)
    (hz : ∀ i j, (L*A) i j ≠ 0 → i = j ∨ z i < z j) :
    Flag (graded t d A) (graded t e (L*A)) := by
  refine ⟨lift h L (D := 1) (by decide) hl (fun i j ↦ (one_mul _).symm),z,?_⟩
  intro i j ne
  exact hz _ _ (fun e ↦ ne (by simp [graded,e]))

theorem diagonal (h : Half g t) (A : Matrix J J ℤ) (e : J → ℕ)
    (i : J) (he : e i ≤ 2) (hn : A i i ≠ 0) :
    g.val (graded t e A i i) = units (e i) / (4:ℝ) := by
  simp only [graded,Matrix.of_apply,g.mul,h.constant _ hn,mul_one,h.power he]

end DegreeInvariants.Cone
