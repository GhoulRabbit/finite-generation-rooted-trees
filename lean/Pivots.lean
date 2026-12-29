import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel

/-! Pivots of an arbitrary linear subspace of a product. -/
namespace Batch

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def pivot (D : Submodule K (Fin d → V)) (i : Fin d) : Submodule K V where
  carrier := {v | ∃ x ∈ D, (∀ r < i, x r = 0) ∧ x i = v}
  add_mem' := by
    rintro _ _ ⟨x,hx,ex,rfl⟩ ⟨y,hy,ey,rfl⟩
    exact ⟨_,D.add_mem hx hy,fun r hr => by simp [ex r hr,ey r hr],rfl⟩
  zero_mem' := ⟨0,D.zero_mem,fun _ _ => rfl,rfl⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,ex,rfl⟩
    exact ⟨_,D.smul_mem a hx,fun r hr => by simp [ex r hr],rfl⟩


theorem pivot_bound [Finite V] (D : Submodule K (Fin d → V)) :
    (∏ i, Nat.card (pivot D i)) ≤ Nat.card D := by
  have h : ∀ i, ∀ v : pivot D i, ∃ x ∈ D, (∀ r < i, x r = 0) ∧ x i = v.val :=
    fun _ v => v.property
  choose t ht et lt using h
  let f : (∀ i, pivot D i) → D := fun v =>
    ⟨∑ i, t i (v i), D.sum_mem fun i _ => ht i (v i)⟩
  rw [← Nat.card_pi]
  apply Nat.card_le_card_of_injective f
  intro a b hab
  have e := congrArg Subtype.val hab
  change ∑ i, t i (a i) = ∑ i, t i (b i) at e
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have l := congrFun e i
    rw [Finset.sum_apply,Finset.sum_apply,← sub_eq_zero,← Finset.sum_sub_distrib,
      Finset.sum_eq_single i] at l
    · apply Subtype.ext
      rwa [lt,lt,sub_eq_zero] at l
    · intro r _ ne
      rcases lt_or_gt_of_ne ne with hi|hi
      · rw [ih r hi, sub_self]
      · rw [et _ _ i hi,et _ _ i hi,sub_self]
    · simp

variable [Finite K] [Finite V] {s b : ℕ}

theorem many_small (D : Submodule K (Fin (2*s) → V))
    (hd : Nat.card D ≤ Nat.card K ^ (s * b)) :
    s ≤ (Finset.univ.filter fun i => Nat.card (pivot D i) ≤ Nat.card K ^ b).card := by
  let q := Nat.card K
  let r := fun i => Nat.card (pivot D i)
  let S := Finset.univ.filter fun i => r i ≤ q ^ b
  change s ≤ S.card
  by_contra! hs
  have m : s < Sᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  have g : (q^b+1) ^ Sᶜ.card ≤ ∏ i, r i := by
    calc
      _ = ∏ _i ∈ Sᶜ, (q^b+1) := by rw [Finset.prod_const]
      _ = ∏ i, (if i ∈ Sᶜ then q^b+1 else 1) := by
        rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro i _
        split
        · next h =>
            simp only [Finset.mem_compl,S,Finset.mem_filter,Finset.mem_univ,true_and,
              not_le] at h
            exact h
        · exact Nat.card_pos
  have x : q^(s*b) < (q^b+1)^Sᶜ.card := by
    rw [mul_comm s b, pow_mul]
    have xe : (q^b)^s ≤ (q^b+1)^s := Nat.pow_le_pow_left (Nat.le_succ _) _
    apply lt_of_le_of_lt xe
    exact Nat.pow_lt_pow_right (Nat.succ_lt_succ (pow_pos (show 0 < q from Nat.card_pos) _)) m
  exact not_le_of_gt x (g.trans ((pivot_bound D).trans hd))

end Batch

#print axioms Batch.pivot_bound
#print axioms Batch.many_small
