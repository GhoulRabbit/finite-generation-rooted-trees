import TreeCover
import TreeLower

/-! A Hausdorff-dimension counterexample with the standard metric. -/
namespace Alternating
open Filter Topology MeasureTheory
open scoped ENNReal NNReal
attribute [local instance] treeMetric compactTree groupTopology

variable {p : ℕ}

theorem normalized_metric [Fact (1 < p)] [NeZero p] (x y : W p) (n : ℕ) :
    edist x y ≤ (Nat.card (imageAt n (⊤ : Subgroup (W p))) : ℝ≥0∞)⁻¹ ↔
      level p n x = level p n y := by
  have r := rad_power p n 1
  rw [mul_one,ENNReal.rpow_one,ENNReal.rpow_natCast] at r
  rw [full_order,Nat.cast_pow,← r,edist_dist,rad,
    ENNReal.ofReal_le_ofReal_iff (radius_pos p n).le]
  exact dist_radius x y n

theorem subgroup_dimension [Fact (1 < p)] [NeZero p] (hp : Nat.Prime p)
    (G : Subgroup (W p)) (hg : IsClosed (G : Set (W p))) :
    dimH (G : Set (W p)) = ENNReal.ofReal (dimension G) := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hg.isCompact
  have e := (isometry_subtype_coe (s:=(G : Set (W p)))).dimH_image Set.univ
  rw [Set.image_univ,Subtype.range_coe] at e
  exact e.trans (le_antisymm (upper_dim hp G) (lower_dim hp G))

theorem metric_counterexample (p : ℕ) (hp : Nat.Prime p) :
    letI : Fact (1 < p) := ⟨hp.one_lt⟩
    ∃ G : Subgroup (W p), IsClosed (G : Set (W p)) ∧
      (∀ n, density G (n+1) = (cost p n : ℝ) / (cost p (n+1) : ℝ)) ∧
      Tendsto (density G) atTop (𝓝 (1 / (p:ℝ))) ∧
      dimH (G : Set (W p)) = ENNReal.ofReal (1 / (p:ℝ)) ∧
      0 < dimH (G : Set (W p)) ∧
      ∀ (k : ℕ) (x : Fin k → W p), (∀ i, x i ∈ G) →
        closedSpan x ≤ G ∧ dimH (closedSpan x : Set (W p)) = 0 := by
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨G,cl,eq,lim,dim,pos,zero⟩ := negative p hp
  have e := subgroup_dimension hp G cl
  refine ⟨G,cl,eq,lim,e.trans (congrArg ENNReal.ofReal dim),e.symm ▸ ENNReal.ofReal_pos.mpr pos,?_⟩
  intro k x hx
  obtain ⟨inc,h⟩ := zero k x hx
  refine ⟨inc,?_⟩
  have cls : IsClosed (closedSpan x : Set (W p)) := isClosed_closure
  rw [subgroup_dimension hp (closedSpan x) cls,h,ENNReal.ofReal_zero]

end Alternating

#print axioms Alternating.normalized_metric
#print axioms Alternating.subgroup_dimension
#print axioms Alternating.metric_counterexample
