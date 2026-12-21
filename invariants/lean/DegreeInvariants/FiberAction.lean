module

public import DegreeInvariants.RealPencilRank

/-!
# The real tensor rank of a projected action

There is one real scalar at each real output and one complex scalar
at each conjugate pair of nonreal outputs. The two index maps specify
how often to reuse a scalar. No equality of fiber lengths is assumed.
Real inputs of a complex pair are represented by two coordinates.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberRank
open Module LinearMap

variable {I J P Q K : Type} [Fintype I] [Fintype J]

def splitAction (K : Type) [Field K] (p : I → P) (a : P → K) (x : I → K) (i : I) :=
  a (p i) * x i

theorem split_exact (K : Type) [Field K] (p : I → P) :
    Exact K (splitAction K p) (Fintype.card I) := by
  constructor
  · exact ⟨I,inferInstance,fun i ↦ LinearMap.proj (p i),LinearMap.proj,
      LinearMap.id,le_rfl,fun _ _ ↦ rfl⟩
  intro n h
  simpa only [finrank_pi] using unit_lower (K := K) (f := splitAction K p)
    (fun _ ↦ 1) (fun x ↦ funext fun i ↦ one_mul (x i)) h

abbrev Pair (J : Type) := (J → ℝ) × (J → ℝ)
abbrev Space (I J : Type) := (I → ℝ) × Pair J
abbrev Slots (I J : Type) := I ⊕ J ⊕ J ⊕ J

def act (p : I → P) (q : J → Q) (a : Space P Q) (v : Space I J) : Space I J :=
  (fun i ↦ a.1 (p i) * v.1 i,
   fun j ↦ a.2.1 (q j)*v.2.1 j - a.2.2 (q j)*v.2.2 j,
   fun j ↦ a.2.1 (q j)*v.2.2 j + a.2.2 (q j)*v.2.1 j)

def read (p : I → P) (q : J → Q) : Slots I J → Dual ℝ (Space P Q)
  | .inl i => (LinearMap.proj (p i)).comp (LinearMap.fst _ _ _)
  | .inr (.inl j) => (LinearMap.proj (q j)).comp
      ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  | .inr (.inr (.inl j)) => (LinearMap.proj (q j)).comp
      ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
  | .inr (.inr (.inr j)) => (LinearMap.proj (q j)).comp
      ((LinearMap.fst _ _ _ + LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

def write : (Slots I J → ℝ) →ₗ[ℝ] Space I J where
  toFun x := (fun i ↦ x (.inl i),
    fun j ↦ x (.inr (.inl j)) - x (.inr (.inr (.inl j))),
    fun j ↦ x (.inr (.inr (.inr j))) - x (.inr (.inl j)) - x (.inr (.inr (.inl j))))
  map_add' := by
    intro x y
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext j <;>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' := by
    intro c x
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext j <;>
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
        smul_eq_mul] <;> ring

theorem three_products (p : I → P) (q : J → Q) :
    Products ℝ (act p q) (Fintype.card I + 3*Fintype.card J) := by
  refine ⟨Slots I J,inferInstance,read p q,read (fun i ↦ i) (fun j ↦ j),write,?_,?_⟩
  · simp only [Slots,Fintype.card_sum]
    omega
  intro a v
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  change (a.2.1 (q j) + a.2.2 (q j))*(v.2.1 j + v.2.2 j) -
    a.2.1 (q j)*v.2.1 j - a.2.2 (q j)*v.2.2 j =
    a.2.1 (q j)*v.2.2 j + a.2.2 (q j)*v.2.1 j
  ring

def embed : Pair J →ₗ[ℝ] Space I J := LinearMap.prod 0 LinearMap.id

def rotate : Pair J →ₗ[ℝ] Pair J :=
  (- LinearMap.snd ℝ _ _).prod (LinearMap.fst ℝ _ _)

theorem action_exact (p : I → P) (q : J → Q) :
    Exact ℝ (act p q) (Fintype.card I + 3*Fintype.card J) := by
  refine ⟨three_products p q,?_⟩
  intro n ha
  let one : Space P Q := (1,1,0)
  let turn : Space P Q := (0,0,1)
  have hj (v : Pair J) : rotate (rotate v) = -v := by
    change (-v.1, -v.2) = _
    rfl
  have hi : Function.Injective (embed (I := I) (J := J)) := by
    intro u v h
    exact congrArg Prod.snd h
  have h₁ (v : Space I J) : act p q one v = v := by simp [act,one]
  have h₂ (v : Pair J) : act p q turn (embed v) = embed (rotate v) := by
    change act p q turn (0,v) = (0,-v.2,v.1)
    simp [act,turn]
    exact ⟨rfl,rfl⟩
  have h := rotation_lower one turn embed hi rotate hj h₁ h₂ ha
  simp only [Space,Pair,finrank_prod,finrank_pi] at h
  omega

/-- The rank expression is the number of input coordinates above real
outputs, even when an output has no real root above it. -/
theorem real_mass (p : I → P) (q : J → Q) {r : ℕ} (hr : Exact ℝ (act p q) r) :
    3*(Fintype.card I + 2*Fintype.card J) = Fintype.card I + 2*r := by
  have he := action_exact p q
  have hh := Nat.le_antisymm (hr.2 _ he.1) (he.2 _ hr.1)
  omega

end DegreeInvariants.FiberRank
