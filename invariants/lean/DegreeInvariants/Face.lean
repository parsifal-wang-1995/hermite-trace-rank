module

public import DegreeInvariants.Linearization

/-!
# Generic simplicity and nonvanishing of proper subsums

Each row has its own independent coefficient slots. A lift to the dual
numbers gives a solution to every inhomogeneous linearized system.
Squareness turns this surjectivity into injectivity.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open TrivSqZeroExt
variable {F I : Type*} [Field F] [Fintype I] {J : I → Type*}

/-- The exponents have been translated into the nonnegative orthant.
A single bound d per variable is sufficient to clear all denominators. -/
structure Data (F : Type*) (J : I → Type*) where
  c : ∀ i, J i → F
  α : ∀ i, J i → I → ℕ
  d : I → ℕ
  bound : ∀ i j v, α i j v ≤ d v

namespace Data

variable (D : Data F J)

def value (p q : I → F) (b : ∀ i, J i → F) (i : I) (j : J i) : F :=
  D.c i j * b i j * term (D.α i j) D.d p q

def jacobian (s : ∀ i, Finset (J i)) (T : ∀ i, J i → F) : (I → F) →ₗ[F] (I → F) where
  toFun x i := ∑ j ∈ s i, T i j * weight (D.α i j) x
  map_add' x y := by
    funext i
    simp [weight, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, weight, smul_eq_mul, Finset.mul_sum]
    simp only [mul_left_comm a]

def lifted (s : ∀ i, Finset (J i)) (b : ∀ i, J i → F)
    (φ : F →+* TrivSqZeroExt F F) (u v : I → TrivSqZeroExt F F) : Prop :=
  ∀ i, ∑ j ∈ s i, φ (D.c i j) * inl (b i j) * term (D.α i j) D.d u v = 0

variable {D} {p q : I → F} {b : ∀ i, J i → F} {s : ∀ i, Finset (J i)}

theorem linearize (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    {φ : F →+* TrivSqZeroExt F F} (base : ∀ x, (φ x).fst = x)
    {u v : I → TrivSqZeroExt F F} (hu : ∀ i, (u i).fst = p i) (hv : ∀ i, (v i).fst = q i)
    (e : D.lifted s b φ u v) (i : I) :
    (∑ j ∈ s i, D.value p q b i j) = 0 ∧
    (∑ j ∈ s i, (φ (D.c i j)).snd * (b i j * term (D.α i j) D.d p q)) +
      D.jacobian s (D.value p q b) (slope u - slope v) i = 0 :=
  tangent_row (c := D.c i) (b := b i) (D.bound i) p q hp hq φ base u v hu hv (s i) (e i)

theorem prescribe (gen : Vary D.c) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hb : ∀ i j, b i j ≠ 0) (a : ∀ i, J i → F) :
    ∃ φ : F →+* TrivSqZeroExt F F, (∀ x, (φ x).fst = x) ∧
      ∀ i j, (φ (D.c i j)).snd * (b i j * term (D.α i j) D.d p q) = a i j := by
  obtain ⟨φ,base,acts⟩ := gen (fun i j => a i j / (b i j * term (D.α i j) D.d p q))
  refine ⟨φ,base,fun i j => ?_⟩
  rw [acts, div_mul_cancel₀ _ (mul_ne_zero (hb i j) (term_ne hp hq))]

theorem simple (gen : Vary D.c) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hb : ∀ i j, b i j ≠ 0) (hs : ∀ i, (s i).Nonempty)
    (lift : ∀ φ : F →+* TrivSqZeroExt F F, (∀ x, (φ x).fst = x) →
      ∃ u v : I → TrivSqZeroExt F F, (∀ i, (u i).fst = p i) ∧ (∀ i, (v i).fst = q i) ∧
        D.lifted s b φ u v) :
    (∀ i, ∑ j ∈ s i, D.value p q b i j = 0) ∧
      Function.Injective (D.jacobian s (D.value p q b)) := by
  classical
  choose k hk using hs
  constructor
  · obtain ⟨φ,base,_⟩ := gen 0
    obtain ⟨u,v,hu,hv,e⟩ := lift φ base
    exact fun i => (linearize hp hq base hu hv e i).1
  rw [LinearMap.injective_iff_surjective]
  intro y
  obtain ⟨φ,base,acts⟩ := prescribe gen hp hq hb
    (fun i j => if j = k i then -y i else 0)
  obtain ⟨u,v,hu,hv,e⟩ := lift φ base
  refine ⟨slope u - slope v, funext fun i => ?_⟩
  have eq := (linearize hp hq base hu hv e i).2
  symm
  apply neg_add_eq_zero.mp
  simpa [acts,hk] using eq

/-- If all the full rows and a nonempty selected part of every row lift
under the same perturbations, every selected part is the full row. -/
theorem no_subsum [∀ i, Fintype (J i)]
    (gen : Vary D.c) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hb : ∀ i j, b i j ≠ 0) (hs : ∀ i, (s i).Nonempty)
    (lift : ∀ φ : F →+* TrivSqZeroExt F F, (∀ x, (φ x).fst = x) →
      ∃ u v : I → TrivSqZeroExt F F, (∀ i, (u i).fst = p i) ∧ (∀ i, (v i).fst = q i) ∧
        D.lifted s b φ u v ∧ D.lifted (fun _ => Finset.univ) b φ u v) :
    ∀ i j, j ∈ s i := by
  classical
  have inj := (simple (D := D) gen hp hq hb hs (by
    intro φ base
    obtain ⟨u,v,hu,hv,e,_⟩ := lift φ base
    exact ⟨u,v,hu,hv,e⟩)).2
  intro k j
  by_contra bad
  have slot : ∃ f : ∀ i, J i, f k = j := by
    choose g _ using hs
    exact ⟨Function.update g k j, Function.update_self ..⟩
  obtain ⟨f,hf⟩ := slot
  obtain ⟨φ,base,acts⟩ := prescribe gen hp hq hb
    (fun i l => if i = k ∧ l = f i then 1 else 0)
  obtain ⟨u,v,hu,hv,e,e'⟩ := lift φ base
  have hz : slope u - slope v = 0 := by
    apply inj
    rw [map_zero]
    funext i
    have eq := (linearize hp hq base hu hv e i).2
    have h : ∀ l ∈ s i, (φ (D.c i l)).snd * (b i l * term (D.α i l) D.d p q) = 0 := by
      intro l hl
      rw [acts, ite_eq_right]
      intro he
      obtain ⟨rfl,rfl⟩ := he
      exact bad (hf ▸ hl)
    simpa only [Finset.sum_eq_zero h, zero_add, Pi.zero_apply] using eq
  have eq := (linearize hp hq base hu hv e' k).2
  simp [hz,acts] at eq

end Data
end DegreeInvariants.Sheets
