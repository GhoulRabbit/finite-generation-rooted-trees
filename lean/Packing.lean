import Orders
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Support.Basic
import Mathlib.GroupTheory.Perm.Support.Disjoint
import Mathlib.GroupTheory.Perm.Support.Finset.Basic
import Mathlib.GroupTheory.Perm.Support.Finset.Card
import Mathlib.GroupTheory.Perm.Support.NoncommProd

/-!
All the coordinates that have the same marked images on a generating
tuple impose just one constraint. The bound depends on an orbit size,
not on how many copies of that orbit size occur.
-/

namespace Alternating
variable {G Q : Type*} [Group G] [Group Q] {k : ℕ}

theorem inside_closure {H : Subgroup G} {x : Fin k → G}
    (hx : H = Subgroup.closure (Set.range x)) :
    ∃ a : Fin k → H, Subgroup.closure (Set.range a) = ⊤ := by
  let a : Fin k → H := fun i => ⟨x i,by
    rw [hx]
    exact Subgroup.subset_closure (Set.mem_range_self i)⟩
  refine ⟨a, ?_⟩
  apply Subgroup.map_injective H.subtype_injective
  rw [MonoidHom.map_closure,← Set.range_comp]
  change Subgroup.closure (Set.range x) = _
  rw [← hx]
  exact le_antisymm (fun z hz => ⟨⟨z,hz⟩,Subgroup.mem_top _,rfl⟩) (Subgroup.map_subtype_le _)

theorem hom_count (Q : Type*) [Group Q] [Finite Q] {a : Fin k → G}
    (gen : Subgroup.closure (Set.range a) = ⊤) :
    Nat.card (G →* Q) ≤ (Nat.card Q)^k := by
  have inj : Function.Injective (fun f : G →* Q => fun i => f (a i)) := by
    intro f g h
    have e : Set.EqOn f g (Set.range a) := by
      rintro _ ⟨i,rfl⟩
      exact congrFun h i
    apply MonoidHom.ext
    intro x
    exact MonoidHom.eqOn_closure e (show x ∈ Subgroup.closure (Set.range a) by rw [gen]; exact Subgroup.mem_top _)
  have b := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fun] at b
  simpa using b

theorem pack [Finite G] (Q : Type*) [Group Q] [Finite Q] {a : Fin k → G}
    (gen : Subgroup.closure (Set.range a) = ⊤)
    {U : Type*} [Finite U] (f : G → U)
    (sep : ∀ g h : G, f g = f h → (∀ t : G →* Q, t g = t h) → g = h) :
    Nat.card G ≤ Nat.card U * Nat.card Q ^ (Nat.card Q ^ k) := by
  let : Finite (G →* Q) := Finite.of_injective (fun t : G →* Q => (t : G → Q))
    (fun _ _ h => MonoidHom.ext (congrFun h))
  let F : G → U × ((G →* Q) → Q) := fun g => (f g,fun t => t g)
  have inj : Function.Injective F := by
    intro g h w
    exact sep g h (congrArg Prod.fst w) (congrFun (congrArg Prod.snd w))
  have b := Nat.card_le_card_of_injective F inj
  rw [Nat.card_prod,Nat.card_fun] at b
  exact le_trans b (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos (hom_count Q gen)))

theorem test_orbit {T B : Type*} [MulAction G T] (x : T)
    (f : MulAction.orbit G x → B) (hf : Function.Injective f) {g h : G}
    (e : ∀ t : G →* Equiv.Perm B, t g = t h) :
    g • x = h • x := by
  classical
  let d := Equiv.ofInjective f hf
  let v : MulAction.orbit G x := ⟨x,MulAction.mem_orbit_self x⟩
  let t := (Equiv.Perm.extendDomainHom d).comp
    (MulAction.toPermHom G (MulAction.orbit G x))
  have w := congrArg (fun r : Equiv.Perm B => r (d v).val) (e t)
  simp only [t,MonoidHom.comp_apply,Equiv.Perm.extendDomainHom_apply,
    Equiv.Perm.extendDomain_apply_image] at w
  have q : g • v = h • v := d.injective (Subtype.ext w)
  exact congrArg Subtype.val q

end Alternating

#print axioms Alternating.inside_closure
#print axioms Alternating.hom_count
#print axioms Alternating.pack
#print axioms Alternating.test_orbit
