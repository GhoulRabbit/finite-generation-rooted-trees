import TreeMetric
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Compactness via the product of the finite vertex-label spaces. -/
namespace Alternating
open Filter Topology MeasureTheory
open scoped ENNReal

attribute [local instance] congruence discreteLevel discreteLevel' groupTopology

local instance labelTopology (p : ℕ) : TopologicalSpace (ZMod p) := ⊥
local instance labelDiscrete (p : ℕ) : DiscreteTopology (ZMod p) := ⟨rfl⟩

theorem labels_continuous (p : ℕ) [NeZero p] : Continuous (ofLabels (p:=p)) := by
  apply all_levels
  intro n
  have a : Continuous (topTable (p:=p) n) :=
    continuous_pi fun i => continuous_apply i.val
  let f : Table p n → Equiv.Perm (Word p n) := fun d => level p n (ofLabels (fill d))
  have h : Continuous f := continuous_of_discreteTopology
  convert h.comp a using 1
  funext d
  exact full_read.mpr (table_fill (topTable n d)).symm

theorem compactTree (p : ℕ) [NeZero p] : CompactSpace (W p) := by
  have surj : Function.Surjective (ofLabels (p:=p)) := by
    intro x
    refine ⟨localDigit x, digits_unique ?_⟩
    intro i u
    rw [digit_encode]
  constructor
  simpa only [Set.image_univ,surj.range_eq] using isCompact_univ.image (labels_continuous p)

end Alternating

#print axioms Alternating.labels_continuous
