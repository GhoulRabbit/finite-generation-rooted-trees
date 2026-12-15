import TreeScale

/-! The upper estimate uses the finite cover by fibers at each depth. -/
namespace Alternating
open Filter Topology MeasureTheory
open scoped ENNReal NNReal
attribute [local instance] treeMetric

variable {p : ℕ} [Fact (1 < p)]

theorem fiber_small (G : Subgroup (W p)) (n : ℕ) (i : imageAt n G) :
    EMetric.diam (finiteView G n ⁻¹' {i}) ≤ rad p n := by
  refine EMetric.diam_le fun x hx y hy => (finiteView_iff G n x y).mpr ?_
  exact (show finiteView G n x = i from hx).trans (Eq.symm hy)

variable [NeZero p]

theorem upper_dim (hp : Nat.Prime p) (G : Subgroup (W p)) :
    dimH (Set.univ : Set G) ≤ ENNReal.ofReal (dimension G) := by
  letI := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : ∀ n, Fintype (imageAt n G) := fun n => Fintype.ofFinite _
  apply dimH_le
  intro d hd
  by_contra! h
  have dgt : dimension G < d := by
    by_contra! h'
    exact not_le_of_gt h (by simpa using ENNReal.ofReal_le_ofReal h')
  have hf : ∃ᶠ n in atTop, density G n < d :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le _ (density_le hp G)) dgt
  let U := fun n i => finiteView G n ⁻¹' ({i} : Set (imageAt n G))
  have cover (n : ℕ) : Set.univ ⊆ ⋃ i, U n i := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨finiteView G n x,rfl⟩
  have h₁ := Measure.hausdorffMeasure_le_liminf_sum (d:ℝ) (Set.univ : Set G)
    (rad p) (rad_tends p) U (Eventually.of_forall (fiber_small G))
    (Eventually.of_forall cover)
  have h₂ : liminf (fun n => ∑ i, EMetric.diam (U n i) ^ (d:ℝ)) atTop ≤ 1 := by
    refine liminf_le_of_frequently_le ?_ (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun _ => bot_le))
    apply (hf.and_eventually (eventually_gt_atTop (0:ℕ))).mono
    rintro n ⟨he,hn⟩
    have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      ENNReal.rpow_le_rpow (fiber_small G n i) d.property)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at a
    exact a.trans (upper_ball hp G hn he)
  rw [hd] at h₁
  exact (not_le_of_gt ENNReal.one_lt_top) (h₁.trans h₂)

end Alternating

#print axioms Alternating.fiber_small
#print axioms Alternating.upper_dim
