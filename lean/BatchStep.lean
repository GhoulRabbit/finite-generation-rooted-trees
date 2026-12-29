import Shifts

/-! Anti-concentration for a table of jointly dependent evaluations. -/
namespace Batch

variable {X Y I : Type*} [Finite X] [Finite Y] [Fintype I]

theorem fiber_sum_bound (P : Y → X → Prop) (B : I → Y → Prop) (r u : ℕ)
    (g : ∀ y, (∀ i, ¬ B i y) → Nat.card {x // P y x} * r ≤ Nat.card X)
    (b : ∀ i, Nat.card {y // B i y} * r ≤ u * Nat.card Y) :
    Nat.card {z : Y × X // P z.1 z.2} * r ≤
      (1 + Fintype.card I * u) * Nat.card (Y × X) := by
  classical
  let := Fintype.ofFinite Y
  let f : {z : Y × X // P z.1 z.2} → (Σ y, {x // P y x}) :=
    fun z => ⟨z.val.1,z.val.2,z.property⟩
  have fi : Function.Injective f := by
    apply Function.LeftInverse.injective
      (g := fun z => ⟨(z.1,z.2.val),z.2.property⟩)
    intro a
    rfl
  have e (y : Y) : Nat.card {x // P y x} * r ≤
      Nat.card X + ∑ i : I, if B i y then Nat.card X * r else 0 := by
    by_cases hy : ∃ i, B i y
    · obtain ⟨i,hi⟩ := hy
      have h := Finset.single_le_sum
        (f := fun j : I => if B j y then Nat.card X * r else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [ite_eq_left hi] at h
      exact (Nat.mul_le_mul_right r (Nat.card_le_card_of_injective _ Subtype.val_injective)).trans
        (h.trans (Nat.le_add_left _ _))
    · exact (g y (not_exists.mp hy)).trans (Nat.le_add_right _ _)
  have ei (i : I) : (∑ y : Y, if B i y then Nat.card X * r else 0)
      ≤ u * Nat.card Y * Nat.card X := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, mul_comm (Nat.card X),← mul_assoc]
    exact Nat.mul_le_mul_right _ (b i)
  have w := Nat.mul_le_mul_right r (Nat.card_le_card_of_injective f fi)
  rw [Nat.card_sigma,Finset.sum_mul] at w
  have z := w.trans (Finset.sum_le_sum (fun y _ => e y))
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,← Nat.card_eq_fintype_card] at z
  apply le_trans z
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ei i)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  apply (Nat.add_le_add_left h _).trans
  rw [Nat.card_prod]
  exact le_of_eq (by ring)

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup X] [Module K X]
    [AddCommGroup V] [Module K V] [Finite V] {s b c : ℕ}

theorem next_batch (F : Y → X →ₗ[K] V) (v : X)
    (h : Bound K (fun y => F y v) s b c) :
    Bound K (fun z : Y × (Fin (2*s) → X) => fun i => F z.1 (z.2 i))
      s (s*b) (1 + 2*s*c) := by
  intro D hd a
  let S := Finset.univ.filter fun i => Nat.card (pivot D i) ≤ Nat.card K ^ b
  let B : S → Y → Prop := fun i y => F y v ∈ pivot D i.val
  let P : Y → (Fin (2*s) → X) → Prop := fun y x => (fun i => F y (x i)) - a ∈ D
  have r := fiber_sum_bound P B (Nat.card K ^ s) c
  have n : Fintype.card S ≤ 2*s := by
    rw [Fintype.card_coe]
    exact S.card_le_univ.trans (le_of_eq (Fintype.card_fin _))
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right c n) 1))
  apply r
  · intro y hy
    exact good_fiber D S (many_small D hd) (F y) v (fun i hi => hy ⟨i,hi⟩) a
  · intro i
    have t := h (pivot D i.val) (Finset.mem_filter.mp i.property).2 0
    simpa only [sub_zero,B] using t

end Batch

#print axioms Batch.fiber_sum_bound
#print axioms Batch.next_batch
