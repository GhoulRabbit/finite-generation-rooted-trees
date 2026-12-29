import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
The full group of p-adic tree automorphisms, written as permutations
of rays. Its local permutations are exactly the translations. The digit
assignment is indexed by all vertices, starting with the root.
-/

namespace Alternating

abbrev Ray (p : ℕ) := ℕ → ZMod p
abbrev Word (p n : ℕ) := Fin n → ZMod p
abbrev Label (p : ℕ) := (i : ℕ) → Word p i → ZMod p
variable {p : ℕ}

def take (n : ℕ) (x : Ray p) : Word p n := fun j => x j.val

def extend {n : ℕ} (u : Word p n) : Ray p :=
  fun i => if h : i < n then u ⟨i,h⟩ else 0

@[simp] theorem take_extend {n : ℕ} (u : Word p n) : take n (extend u) = u := by
  funext i
  simp [take,extend,i.isLt]

theorem previous {x y : Ray p} {m n : ℕ} (h : take n x = take n y)
    (hm : m ≤ n) : take m x = take m y := by
  funext i
  exact congrFun h ⟨i,lt_of_lt_of_le i.isLt hm⟩

def Causal (f : Ray p → Ray p) : Prop :=
  ∀ (x y : Ray p) (i : ℕ), take i x = take i y → f x i - x i = f y i - y i

theorem Causal.iff_take {f : Ray p → Ray p} (hf : Causal f)
    (n : ℕ) (x y : Ray p) : take n (f x) = take n (f y) ↔ take n x = take n y := by
  constructor
  · intro h
    have hh (i : ℕ) (hi : i < n) : x i = y i := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        have w : take i x = take i y := by
          funext j
          exact ih j j.isLt (lt_trans j.isLt hi)
        have e : f x i = f y i := congrFun h ⟨i,hi⟩
        have he := hf x y i w
        rw [e] at he
        exact sub_right_injective he
    funext i
    exact hh i i.isLt
  · intro h
    funext i
    have e : x i = y i := congrFun h i
    have he := hf x y i (previous h i.isLt.le)
    rw [e] at he
    exact sub_left_injective he

def ambient (p : ℕ) : Subgroup (Equiv.Perm (Ray p)) where
  carrier := {g | Causal g}
  one_mem' := by
    intro x y i _
    simp
  mul_mem' := by
    intro a b ha hb x y i h
    change Causal a at ha
    change Causal b at hb
    change a (b x) i - x i = a (b y) i - y i
    rw [← sub_add_sub_cancel (a (b x) i) (b x i) (x i),
      ← sub_add_sub_cancel (a (b y) i) (b y i) (y i),
      ha _ _ i ((hb.iff_take i x y).mpr h), hb x y i h]
  inv_mem' := by
    intro a ha x y i h
    change Causal a at ha
    have h' : take i (a⁻¹ x) = take i (a⁻¹ y) := by
      apply (ha.iff_take i _ _).mp
      simpa using h
    have e := ha _ _ i h'
    simpa using congrArg Neg.neg e

abbrev W (p : ℕ) := ↥(ambient p)

theorem prefix_iff (g : W p) (n : ℕ) (x y : Ray p) :
    take n (g.val x) = take n (g.val y) ↔ take n x = take n y :=
  Causal.iff_take g.property n x y

def encode (d : Label p) (x : Ray p) : Ray p := fun i => d i (take i x) + x i

theorem encode_causal (d : Label p) : Causal (encode d) := by
  intro x y i h
  simp only [encode,add_sub_cancel_right,h]

def decode (d : Label p) (y : Ray p) (i : ℕ) : ZMod p :=
  y i - d i (fun j : Fin i => decode d y j.val)
termination_by i
decreasing_by exact j.isLt

theorem onto (d : Label p) (y : Ray p) : encode d (decode d y) = y := by
  funext i
  unfold encode
  conv => lhs; rhs; rw [decode]
  exact add_sub_cancel _ _

theorem encode_injective (d : Label p) : Function.Injective (encode d) := by
  intro x y h
  funext i
  exact congrFun (((encode_causal d).iff_take (i+1) x y).mp (by rw [h])) ⟨i,lt_add_one i⟩

def ofLabels (d : Label p) : W p :=
  ⟨⟨encode d, decode d,
    fun x => encode_injective d (onto d (encode d x)), onto d⟩,encode_causal d⟩

theorem ofLabels_apply (d : Label p) (x : Ray p) (i : ℕ) :
    (ofLabels d).val x i = d i (take i x) + x i := rfl

def localDigit (g : W p) (i : ℕ) (u : Word p i) :=
  g.val (extend u) i - extend u i

theorem action (g : W p) (x : Ray p) (i : ℕ) :
    g.val x i = localDigit g i (take i x) + x i := by
  have c : Causal g.val := g.property
  unfold localDigit
  rw [c _ x i (take_extend _), sub_add_cancel]

theorem digit_encode (d : Label p) (i : ℕ) (u : Word p i) :
    localDigit (ofLabels d) i u = d i u := by
  simp [localDigit,ofLabels_apply]

end Alternating

#print axioms Alternating.take_extend
#print axioms Alternating.previous
#print axioms Alternating.Causal.iff_take
#print axioms Alternating.prefix_iff
#print axioms Alternating.encode_causal
#print axioms Alternating.onto
#print axioms Alternating.encode_injective
#print axioms Alternating.ofLabels_apply
#print axioms Alternating.action
#print axioms Alternating.digit_encode
