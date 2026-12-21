module

public import DegreeInvariants.MorseRanks
public import DegreeInvariants.GapRecovery

/-!
# A separated diagonal sample with distinct pair sums

The offset contains a linear and a quadratic digit. The linear digits
add without carry. Two sums and two sums of squares therefore determine
the unordered pair. The largest exponent in the sample is cubic in n.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal Gap

variable {n : ℕ} {i j a b : Fin n}

def digit (i : Fin n) : ℕ := i.val + (2*n)*i.val^2

def base (n : ℕ) : ℕ := 1+n+(2*n)*n^2

def weight (i : Fin n) := base n + digit i

theorem digit_bound (i : Fin n) : digit i < base n := by
  unfold digit base
  exact Nat.add_lt_add_of_lt_of_le (by omega)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left i.isLt.le _))

theorem ordered : StrictMono (weight (n := n)) := by
  intro i j hij
  unfold weight digit
  exact Nat.add_lt_add_left (Nat.add_lt_add_of_lt_of_le hij
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hij.le _))) _

private theorem moments {x y u v : ℕ} (h : y ≤ x) (g : v ≤ u) (e : x+y = u+v)
    (d : x^2+y^2 = u^2+v^2) : x = u ∧ y = v := by
  have e' : (x:ℤ)+y = u+v := by exact_mod_cast e
  have d' : (x:ℤ)^2+y^2 = (u:ℤ)^2+v^2 := by exact_mod_cast d
  have hsq : ((x:ℤ)-y)^2 = ((u:ℤ)-v)^2 := by
    nlinarith [congrArg (fun z : ℤ ↦ z^2) e']
  have hd : ((x:ℤ)-y-((u:ℤ)-v))*((x:ℤ)-y+((u:ℤ)-v)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hd with h₁|h₁ <;> omega

theorem pair_unique (h : j ≤ i) (g : b ≤ a) (he : digit i+digit j = digit a+digit b) :
    i = a ∧ j = b := by
  have expand (p q : Fin n) : digit p+digit q = p.val+q.val+2*n*(p.val^2+q.val^2) := by
    unfold digit
    ring
  rw [expand,expand] at he
  have low (p q : Fin n) :
      (p.val+q.val+2*n*(p.val^2+q.val^2))%(2*n) = p.val+q.val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have c := congrArg (fun x ↦ x%(2*n)) he
  rw [low,low] at c
  have hs : i.val^2+j.val^2 = a.val^2+b.val^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*n by omega)
    omega
  obtain ⟨f,k⟩ := moments (show j.val ≤ i.val from h) (show b.val ≤ a.val from g) c hs
  exact ⟨Fin.ext f,Fin.ext k⟩

def bin (i j : Fin n) : Fin (2*base n) :=
  ⟨digit i+digit j,by have hi := digit_bound i; have hj := digit_bound j; omega⟩

theorem location (i j : Fin n) :
    weight i + weight j = 2*base n + (bin i j).val := by
  simp only [weight,bin]
  omega

def encode (S : Finset (Fin n)) (p : Fin n → Fin n) : ListOfOrders (2*base n) :=
  fun k ↦ ∑ i ∈ S, if bin i (p i) = k then 1 else 0

theorem encode_size (S : Finset (Fin n)) (p : Fin n → Fin n) : size (encode S p) = 1+S.card := by
  unfold size encode
  rw [sum_comm]
  simp

theorem encode_hit {S : Finset (Fin n)} (p : Fin n → Fin n) {i : Fin n} (hi : i ∈ S) :
    0 < encode S p (bin i (p i)) := by
  unfold encode
  exact sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨i,hi,by rw [ite_eq_left rfl]; decide⟩

theorem decode {S : Finset (Fin n)} {p q : Fin n → Fin n} (hp : ∀ i, p i ≤ i) (hq : ∀ i, q i ≤ i)
    (eq : encode S p = encode S q) : ∀ i ∈ S, p i = q i := by
  intro i hi
  have h := encode_hit p hi
  rw [eq] at h
  by_contra ne
  suffices encode S q (bin i (p i)) = 0 from h.ne' this
  unfold encode
  refine sum_eq_zero fun j _ ↦ ite_eq_right ?_
  intro e
  obtain ⟨rfl,w⟩ := pair_unique (hq j) (hp i) (congrArg Fin.val e)
  exact ne w.symm

end DegreeInvariants.Morse
