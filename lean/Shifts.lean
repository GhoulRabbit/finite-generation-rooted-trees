import Pivots

/-! A finite counting argument for samples taken along independent directions. -/
namespace Batch

variable {K X V Ω : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup V] [Module K V] {d s b c : ℕ}

def Bound (K : Type*) [Field K] [Module K V] (f : Ω → V) (s b c : ℕ) : Prop :=
  ∀ (D : Submodule K V), Nat.card D ≤ Nat.card K ^ b → ∀ a : V,
    Nat.card {y : Ω // f y - a ∈ D} * Nat.card K ^ s ≤ c * Nat.card Ω

def extZero (S : Finset (Fin d)) (a : S → K) (i : Fin d) :=
  if h : i ∈ S then a ⟨i,h⟩ else 0

theorem shifted_injective (D : Submodule K (Fin d → V)) (S : Finset (Fin d))
    (F : X →ₗ[K] V) (v : X) (hv : ∀ i ∈ S, F v ∉ pivot D i) (a : Fin d → V) :
    Function.Injective (fun t : {x : Fin d → X // (fun i => F (x i)) - a ∈ D} × (S → K)
        => fun i => t.1.val i + extZero S t.2 i • v) := by
  rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,w⟩ he
  have e : ∀ i, x i + extZero S u i • v = y i + extZero S w i • v := congrFun he
  have hsub : ((fun i => F (x i)) - (fun i => F (y i))) ∈ D := by
    simpa only [sub_sub_sub_cancel_right] using D.sub_mem hx hy
  have E : ∀ i, extZero S w i = extZero S u i ∧ x i = y i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have t : extZero S w i = extZero S u i := by
        by_cases hi : i ∈ S
        · by_contra ne
          have h1 := congrArg F (e i)
          rw [map_add,map_add,map_smul,map_smul] at h1
          have h2 : (extZero S w i - extZero S u i) • F v ∈ pivot D i := by
            refine ⟨_, hsub, ?_, ?_⟩
            · intro r hr
              simp only [Pi.sub_apply, (ih r hr).2,sub_self]
            · rw [Pi.sub_apply, sub_smul]
              exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h1,add_comm])
          exact hv i hi (((pivot D i).smul_mem_iff (sub_ne_zero.mpr ne)).mp h2)
        · simp [extZero,hi]
      have ee := e i
      rw [t] at ee
      exact ⟨t,add_right_cancel ee⟩
  have eq : u = w := by
    funext i
    simpa [extZero,i.property] using (E i.val).1.symm
  exact Prod.ext (Subtype.ext (funext fun i => (E i).2)) eq


variable [Finite K] [Finite X]

theorem good_fiber (D : Submodule K (Fin d → V)) (S : Finset (Fin d))
    (hs : s ≤ S.card) (F : X →ₗ[K] V) (v : X) (hv : ∀ i ∈ S, F v ∉ pivot D i)
    (a : Fin d → V) :
    Nat.card {x : Fin d → X // (fun i => F (x i)) - a ∈ D} * Nat.card K ^ s ≤
      Nat.card (Fin d → X) := by
  have g := Nat.card_le_card_of_injective _ (shifted_injective D S F v hv a)
  rw [Nat.card_prod,Nat.card_fun (α := ↥S),Nat.card_eq_fintype_card (α := ↥S),
    Fintype.card_coe] at g
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos hs)).trans g

theorem first_batch [Finite V] (s : ℕ) (F : X →ₗ[K] V) (v : X) (hv : F v ≠ 0) :
    Bound K (fun x : Fin (2*s) → X => fun i => F (x i)) s s 1 := by
  intro D hd a
  let A := {x : Fin (2*s) → X // (fun i => F (x i)) - a ∈ D}
  let f : A × (Fin (2*s) → K) → (Fin (2*s) → X) × D :=
    fun t => ⟨fun i => t.1.val i + t.2 i • v,⟨_, t.1.property⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,w⟩ he
    have hf : (fun i => F (x i)) - a = (fun i => F (y i)) - a :=
      congrArg (fun z => z.2.val) he
    have xy : ∀ i, x i + u i • v = y i + w i • v := congrFun (congrArg Prod.fst he)
    have eq : u = w := by
      funext i
      have e := congrArg F (xy i)
      rw [map_add,map_add,map_smul,map_smul,congrFun (sub_left_inj.mp hf) i] at e
      exact smul_left_injective K hv (add_left_cancel e)
    subst w
    exact Prod.ext (Subtype.ext (funext fun i => add_right_cancel (xy i))) rfl
  have g := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun (α := Fin (2*s)) (β := K),
    Nat.card_eq_fintype_card (α := Fin (2*s)), Fintype.card_fin, show Nat.card K ^ (2*s) = Nat.card K ^ s * Nat.card K ^ s by rw [two_mul,pow_add]] at g
  rw [one_mul]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos (α := K)) s)
  rw [mul_assoc]
  exact g.trans (Nat.mul_le_mul_left _ hd)

end Batch

#print axioms Batch.shifted_injective
#print axioms Batch.good_fiber
#print axioms Batch.first_batch
