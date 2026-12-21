module

public import DegreeInvariants.TropicalKernel

/-!
# The sharp binomial bound for transverse tropical roots

The hypotheses in Cells are the two-term minimum condition,
independence of the n edge directions, and distinctness of the
selected roots. No general-position assumptions on the other
points or a lifting theorem are needed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Tropical.Cells
open Matrix Module Finset Filter Topology

variable {I J P V : Type} [Fintype I] [Fintype J] [Fintype P] [AddCommGroup V] [Module ℝ V]

def samples (s : Cells I J P V) (w : P → I → J) (y : P → ℝ → J → ℝ)
    (t : ℝ) : Matrix P P ℝ := of fun p q ↦
  ∏ i, s.initial p t i (w q i) * y p t (w q i)

variable (s : Cells I J P V)

omit [Fintype J] [Fintype P] in
theorem samples_continuous (w : P → I → J) (y : P → ℝ → J → ℝ) (hy : ∀ p, Continuous (y p)) :
    Continuous (s.samples w y) := by
  apply continuous_matrix
  intro p q
  apply continuous_finsetProd
  intro i _
  exact (Real.continuous_rpow_const (s.gap_nonneg p i (w q i))).mul
    ((continuous_apply _).comp (hy p))

theorem nonsingular_sample (p₀ : P) :
    ∃ (t : ℝ) (y : P → J → ℝ) (w : P → I → J),
      0 < t ∧ Function.Surjective (s.coeff t).mulVecLin ∧
      (∀ p, s.point p t (y p) ∈ (s.coeff t).mulVecLin.ker) ∧
      LinearIndependent ℝ (fun p : P ↦ fun q : P ↦
        (∏ i, t^(-s.minimum p i)) * (∏ i, s.coeff t i (w q i)) *
        ∏ i, s.point p t (y p) (w q i)) := by
  obtain ⟨f,hf⟩ := s.direction
  choose y hy h₀ he hs using s.family
  let W (p : P) (i : I) (j : J) := s.initial p 0 i j * y p 0 j
  have hw : s.Supported W := by
    intro p i j
    dsimp only [W]
    rw [mul_ne_zero_iff,s.initial_active,and_iff_left (h₀ p j)]
  have hli : LinearIndependent ℝ (s.samples (s.corner f) y 0).row := s.corner_matrix hw f hf
  have hev := (eventually_rows (s.samples_continuous (s.corner f) y hy) hli).and (hs p₀)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hi,ho⟩ := (hp.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,fun p ↦ y p t,s.corner f,ht,s.coeff_onto p₀ ht ho,
    fun p ↦ s.common_zero p ht _ (he p t),?_⟩
  change LinearIndependent ℝ (fun p : P ↦ fun q : P ↦
    (∏ i, s.initial p t i (s.corner f q i) * y p t (s.corner f q i))) at hi
  simp_rw [s.product_row _ ht] at hi
  exact hi

/-- The number of transverse mixed points among s monomials and n
equations is at most (s-1 choose n). -/
theorem binomial_bound (s : Cells I J P V) :
    Fintype.card P ≤ (Fintype.card J - 1).choose (Fintype.card I) := by
  cases isEmpty_or_nonempty P with
  | inl h => simp
  | inr h =>
    obtain ⟨t,y,w,_,ho,hx,hli⟩ := s.nonsingular_sample h.some
    have he := subspace_bound _ _ hx w _ _ hli
    rwa [s.dimension ho] at he

end DegreeInvariants.Tropical.Cells
