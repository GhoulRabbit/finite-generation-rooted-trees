import BatchStep
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! A nonzero multilinear form rarely lands in a prescribed small affine space. -/
namespace Batch

variable {K X V W A B : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {s b c n d : ℕ}

theorem recode [Finite B] {f : A → V} {g : B → W} (e : A ≃ B) (l : V ≃ₗ[K] W)
    (eq : ∀ x, g (e x) = l (f x)) (h : Bound K g s b c) :
    Bound K f s b c := by
  intro D hd a
  have r : Nat.card (D.map l.toLinearMap) ≤ Nat.card K ^ b := by
    rw [← Nat.card_congr (Submodule.equivMapOfInjective l.toLinearMap l.injective D).toEquiv]
    exact hd
  let u : {x // f x - a ∈ D} → {x // g x - l a ∈ D.map l.toLinearMap} :=
    fun x => ⟨e x.val, f x.val - a,x.property, by rw [eq,← map_sub]; rfl⟩
  have ui : Function.Injective u := fun _ _ z => Subtype.ext (e.injective (congrArg Subtype.val z))
  rw [Nat.card_congr e]
  exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective u ui)).trans (h _ r _)

def factor (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 2*s*factor s n

abbrev Form (K X : Type*) [Field K] [AddCommGroup X] [Module K X] (n : ℕ) :=
  MultilinearMap (RingHom.id K) (fun _ : Fin n => X) K

def grid (f : Form K X n) (x : Fin n → Fin d → X) (i : Fin n → Fin d) :=
  f (fun r => x r (i r))

def batchMap (f : Form K X (n+1)) (x : Fin n → Fin d → X) :
    X →ₗ[K] ((Fin n → Fin d) → K) where
  toFun v := grid (f.curryLeft v) x
  map_add' u v := by funext i; simp [grid,map_add]
  map_smul' a v := by funext i; simp [grid,map_smul]

variable [Finite K] [Finite X]

theorem one_grid (s : ℕ) (f : Form K X 1) (v : Fin 1 → X) (h : f v ≠ 0) :
    Bound K (grid f (d := 2*s)) s s 1 := by
  let F := f.toLinearMap v 0
  have hv : F (v 0) ≠ 0 := by simpa [F] using h
  apply recode (Equiv.funUnique (Fin 1) (Fin (2*s) → X))
    (LinearEquiv.funCongrLeft K K (Equiv.funUnique (Fin 1) (Fin (2*s))).symm)
    _ (first_batch s F _ hv)
  intro x
  funext i
  change F (x 0 i) = f (fun r => x r (i))
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext r
  have hr : r = 0 := Subsingleton.elim _ _
  rw [hr,Function.update_self]


theorem table_bound (s : ℕ) (n : ℕ) (f : Form K X (n+1))
    (v : Fin (n+1) → X) (h : f v ≠ 0) :
    Bound K (grid f (d := 2*s)) s (s^(n+1)) (factor s (n+1)) := by
  induction n with
  | zero =>
    simpa [factor] using one_grid s f v h
  | succ n ih =>
    have nz : (f.curryLeft (v 0)) (Fin.tail v) ≠ 0 := by
      rwa [MultilinearMap.curryLeft_apply,Fin.cons_self_tail]
    have h' := ih (f.curryLeft (v 0)) (Fin.tail v) nz
    let e := (Fin.consEquiv (fun _ : Fin (n+2) => Fin (2*s) → X)).symm.trans
      (Equiv.prodComm _ _)
    let l := (LinearEquiv.funCongrLeft K K (Fin.consEquiv
      (fun _ : Fin (n+2) => Fin (2*s)))).trans (LinearEquiv.curry K K _ _)
    rw [pow_succ',factor]
    apply recode e l _ (next_batch (batchMap f (d := 2*s)) (v 0) h')
    intro x
    funext i a
    change f (Fin.cons (x 0 i) (fun r => x r.succ (a r))) =
      f (fun r => x r (Fin.cons (α := fun _ : Fin (n+2) => Fin (2*s)) i a r))
    congr 1
    funext r
    cases r using Fin.cases with
    | zero => simp
    | succ j => simp

theorem anti_concentration (s : ℕ) (n : ℕ) (f : Form K X (n+1)) (h : f ≠ 0)
    (D : Submodule K ((Fin (n+1) → Fin (2*s)) → K))
    (hd : Nat.card D ≤ Nat.card K ^ (s^(n+1))) (a : (Fin (n+1) → Fin (2*s)) → K) :
    Nat.card {x : Fin (n+1) → Fin (2*s) → X // grid f x - a ∈ D} * Nat.card K ^ s ≤
      factor s (n+1) * Nat.card (Fin (n+1) → Fin (2*s) → X) := by
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! e
    exact h (MultilinearMap.ext e)
  exact table_bound s n f v hv D hd a

end Batch

#print axioms Batch.recode
#print axioms Batch.one_grid
#print axioms Batch.table_bound
#print axioms Batch.anti_concentration
