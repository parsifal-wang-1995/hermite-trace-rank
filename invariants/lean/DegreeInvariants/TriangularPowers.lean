module

public import DegreeInvariants.DiagonalExtraction
public import DegreeInvariants.RoundedSupply

/-!
# A lower bound for any empirical mixture of triangular presentations

On tensor powers use the sum of the individual heights. Only
linearly many extra labels are required. Taking powers removes
that loss without an entropy estimate or a transitivity hypothesis.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Three Finset
open scoped Classical

variable {O I J G : Type} [CommRing O] [Fintype I] [Fintype J] [Fintype G]

def tensor (M : G → Matrix I J O) {n : ℕ} (s : Fin n → G) :
    Matrix (Fin n → I) (Fin n → J) O :=
  Matrix.of fun x y ↦ ∏ l, M (s l) (x l) (y l)

variable (V : Matrix I J O) (U : G → Matrix J J O)

omit [Fintype J] [Fintype G] in
theorem multiply_words (L : G → Matrix J I O) (hl : ∀ z, L z * V = U z)
    {n : ℕ} (s : Fin n → G) :
    tensor L s * power V n = tensor U s := by
  ext x y
  have expand := Fintype.prod_sum (ι := Fin n) (κ := fun _ ↦ I)
    (fun l i ↦ L (s l) (x l) i * V i (y l))
  rw [Matrix.mul_apply]
  simp only [tensor,power,Matrix.of_apply,← hl,Matrix.mul_apply,expand,prod_mul_distrib]

theorem diagonal_words (g : Integral O) (n : ℕ) :
    (∑ x : Fin n → J, Real.sqrt (∑ s : Fin n → G, g.val (tensor U s x x))) =
      (∑ j, Real.sqrt (∑ z, g.val (U z j j))) ^ n := by
  rw [words]
  refine sum_congr rfl fun x _ ↦ ?_
  have expand := Fintype.prod_sum (ι := Fin n) (κ := fun _ ↦ G)
    (fun l z ↦ g.val (U z (x l) (x l)))
  simp only [tensor,Matrix.of_apply,g.prod,← expand]
  exact Real.sqrt_prod _ (fun l _ ↦ sum_nonneg fun z _ ↦ g.nonneg _)

def ceiling (h : G → J → ℕ) : ℕ := ∑ z, ∑ j, h z j

def grade (h : G → J → ℕ) {n : ℕ} (s : Fin n → G) (x : Fin n → J) :
    Fin (ceiling h * n + 1) :=
  ⟨∑ l, h (s l) (x l),Nat.lt_succ_of_le (calc
    _ ≤ ∑ _ : Fin n, ceiling h := by
      refine sum_le_sum fun l _ ↦ ?_
      exact (single_le_sum (f := h (s l)) (fun _ _ ↦ Nat.zero_le _) (mem_univ (x l))).trans
        (single_le_sum (f := fun z ↦ ∑ j, h z j) (fun _ _ ↦ Nat.zero_le _) (mem_univ (s l)))
    _ = _ := by simp [mul_comm])⟩

theorem same_grade (h : G → J → ℕ)
    (hh : ∀ z i j, U z i j ≠ 0 → i = j ∨ h z i < h z j)
    {n : ℕ} (s : Fin n → G) (x y : Fin n → J)
    (he : grade h s x = grade h s y) (hn : tensor U s x y ≠ 0) : x = y := by
  have each (l : Fin n) := hh (s l) (x l) (y l) (fun e ↦ hn
    (prod_eq_zero (f := fun i ↦ U (s i) (x i) (y i)) (mem_univ l) e))
  have le (l : Fin n) : h (s l) (x l) ≤ h (s l) (y l) := by
    rcases each l with e|lt
    · rw [e]
    exact lt.le
  have eq : (∑ l, h (s l) (x l)) = ∑ l, h (s l) (y l) := congrArg Fin.val he
  funext l
  exact (each l).resolve_right (((sum_eq_sum_iff_of_le (fun i _ ↦ le i)).mp
    eq l (mem_univ _)).not_lt)

variable {g : Integral O} {π : O}

theorem Laws.lower (p : Laws g π) (hu : ∀ z, Flag V (U z)) :
    (∑ j, Real.sqrt (∑ z, g.val (U z j j)))^2 ≤
      p.val (copy V) * Fintype.card G := by
  choose L hl using fun z ↦ (hu z).rows
  choose h hh using fun z ↦ (hu z).height
  apply Three.remove_linear_loss
    (mul_nonneg (p.nonneg _) (Nat.cast_nonneg _)) (ceiling h : ℝ)
  intro n
  have bound := p.extract_bound (power V n)
    (tensor U) (tensor L) (grade h) (multiply_words V U L hl) (same_grade U h hh)
  rw [diagonal_words,p.power_price,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,← pow_mul,mul_comm n, pow_mul] at bound
  rw [mul_pow]
  exact bound.trans_eq (by ring)

end DegreeInvariants.Diagonal
