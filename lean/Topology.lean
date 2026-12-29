import Density
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Algebra.Group.GroupTopology

namespace Alternating
open Filter Topology
variable {p : ℕ}
local instance discreteLevel (p n : ℕ) : TopologicalSpace (Equiv.Perm (Word p n)) := ⊥
local instance discreteLevel' (p n : ℕ) : DiscreteTopology (Equiv.Perm (Word p n)) := ⟨rfl⟩
@[instance_reducible] def congruence (p : ℕ) : TopologicalSpace (W p) :=
  ⨅ n, TopologicalSpace.induced (level p n) inferInstance
attribute [local instance] congruence

local instance levelGroup (p n : ℕ) : IsTopologicalGroup (Equiv.Perm (Word p n)) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

theorem level_continuous (p n : ℕ) : Continuous (level p n) :=
  continuous_iInf_dom (i:=n) continuous_induced_dom

theorem all_levels {Y : Type*} [TopologicalSpace Y] {f : Y → W p}
    (hf : ∀ n, Continuous (fun y => level p n (f y))) : Continuous f :=
  continuous_iInf_rng.mpr (fun n => continuous_induced_rng.mpr (hf n))

local instance groupTopology (p : ℕ) : IsTopologicalGroup (W p) where
  continuous_mul := by
    apply all_levels
    intro n
    simp only [map_mul]
    exact ((level_continuous p n).comp continuous_fst).mul
      ((level_continuous p n).comp continuous_snd)
  continuous_inv := by
    apply all_levels
    intro n
    simp only [map_inv]
    exact (level_continuous p n).inv

theorem levelClosed_isClosed {G : Subgroup (W p)} (hg : LevelClosed G) :
    IsClosed (G : Set (W p)) := by
  have eq : (G : Set (W p)) = ⋂ n, (level p n) ⁻¹' (imageAt n G : Set _) := by
    ext g
    simp only [Set.mem_iInter,Set.mem_preimage,SetLike.mem_coe]
    exact ⟨fun h n => ⟨g,h,rfl⟩,hg g⟩
  rw [eq]
  exact isClosed_iInter fun n => (isClosed_discrete _).preimage (level_continuous p n)

theorem map_top_closure (H : Subgroup (W p)) (n : ℕ) :
    imageAt n H.topologicalClosure = imageAt n H := by
  apply le_antisymm _ (Subgroup.map_mono H.le_topologicalClosure)
  apply Subgroup.map_le_iff_le_comap.mpr
  apply H.topologicalClosure_minimal
  · exact Subgroup.map_le_iff_le_comap.mp le_rfl
  · exact (isClosed_discrete (imageAt n H : Set _)).preimage (level_continuous p n)

def closedSpan {k : ℕ} (x : Fin k → W p) := (Subgroup.closure (Set.range x)).topologicalClosure

theorem actual_generators {k : ℕ} (x : Fin k → W p) : Generated (closedSpan x) k := by
  let t : Fin k → closedSpan x := fun i => ⟨x i,
    (Subgroup.closure (Set.range x)).le_topologicalClosure
      (Subgroup.subset_closure (Set.mem_range_self i))⟩
  refine ⟨t,fun n => ?_⟩
  unfold closedSpan
  rw [map_top_closure, imageAt, MonoidHom.map_closure, ← Set.range_comp]
  rfl

theorem negative (p : ℕ) (hp : Nat.Prime p) :
    ∃ G : Subgroup (W p), IsClosed (G : Set (W p)) ∧
      (∀ n, density G (n+1) = (cost p n : ℝ) / (cost p (n+1) : ℝ)) ∧
      Tendsto (density G) atTop (𝓝 (1 / (p:ℝ))) ∧
      dimension G = 1 / (p:ℝ) ∧ 0 < dimension G ∧
      ∀ (k : ℕ) (x : Fin k → W p), (∀ i, x i ∈ G) →
        closedSpan x ≤ G ∧ dimension (closedSpan x) = 0 := by
  obtain ⟨G,hG,eq,ht,hd,he⟩ := counterexample p hp
  have cl := levelClosed_isClosed hG
  refine ⟨G,cl,eq,ht,hd,hd.symm ▸ one_div_pos.mpr (by exact_mod_cast hp.pos),?_⟩
  intro k x hx
  have incl : closedSpan x ≤ G := by
    apply Subgroup.topologicalClosure_minimal _ _ cl
    apply (Subgroup.closure_le G).mpr
    rintro _ ⟨i,rfl⟩
    exact hx i
  exact ⟨incl,he _ incl k (actual_generators x)⟩

end Alternating

#print axioms Alternating.level_continuous
#print axioms Alternating.all_levels
#print axioms Alternating.levelClosed_isClosed
#print axioms Alternating.map_top_closure
#print axioms Alternating.actual_generators
#print axioms Alternating.negative
