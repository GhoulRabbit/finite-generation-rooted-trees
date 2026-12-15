import FiberMass

namespace Alternating
open Filter Topology MeasureTheory
open scoped ENNReal
attribute [local instance] discreteLevel discreteLevel' groupTopology treeMetric compactTree

variable {p : ℕ}
def finiteView (G : Subgroup (W p)) (n : ℕ) : G →* imageAt n G where
  toFun x := ⟨level p n x.val, x.val,x.property,rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem view_onto (G : Subgroup (W p)) (n : ℕ) : Function.Surjective (finiteView G n) := by
  rintro ⟨g,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

variable [Fact (1 < p)] [NeZero p]

omit [NeZero p] in
theorem level_fiber_open (G : Subgroup (W p)) (n : ℕ) (a : imageAt n G) :
    IsOpen (finiteView G n ⁻¹' {a}) := by
  have eq : finiteView G n ⁻¹' {a} = ((level p n) ∘ (Subtype.val : G → W p)) ⁻¹' {a.val} := by
    ext x
    exact Subtype.ext_iff
  rw [eq]
  exact (isOpen_discrete _).preimage ((level_continuous p n).comp continuous_subtype_val)

theorem exact_mass (G : Subgroup (W p)) [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (a : imageAt n G) :
    Measure.haarMeasure (whole G) (finiteView G n ⁻¹' {a}) =
      (Nat.card (imageAt n G) : ℝ≥0∞)⁻¹ :=
  fiber_measure _ (whole_mass G) (finiteView G n) (view_onto G n)
    (fun x => (level_fiber_open G n x).measurableSet) a

end Alternating

#print axioms Alternating.view_onto
#print axioms Alternating.level_fiber_open
#print axioms Alternating.exact_mass
