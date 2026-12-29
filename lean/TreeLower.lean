import TreeScale

/-! A set of small diameter fits into one cylinder. If equality with the
mass bound fails it fits into every finer cylinder, a contradiction. -/
namespace Alternating
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
attribute [local instance] treeMetric groupTopology

variable {p : ℕ} [Fact (1 < p)] [NeZero p]

theorem mass_at_level (hp : Nat.Prime p) (G : Subgroup (W p)) [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {d : ℝ} {n : ℕ} (hn : 0 < n)
    (hd : d < density G n) (s : Set G) (hs : Metric.ediam s ≤ rad p n) :
    Measure.haarMeasure (whole G) s ≤ rad p n ^ d := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  have hh : s ⊆ finiteView G n ⁻¹' {finiteView G n x} := fun y hy =>
    (finiteView_iff G n y x).mp ((Metric.edist_le_ediam_of_mem hy hx).trans hs)
  apply le_trans (measure_mono hh)
  rw [exact_mass]
  exact lower_ball hp G hn hd

theorem mass_bound (hp : Nat.Prime p) (G : Subgroup (W p)) [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {d : ℝ} (hd : 0 < d)
    {m : ℕ} (hm : ∀ n ≥ m, d < density G n ∧ 0 < n) (s : Set G)
    (hs : Metric.ediam s ≤ rad p m) :
    Measure.haarMeasure (whole G) s ≤ Metric.ediam s ^ d := by
  by_contra! h
  have small : ∀ n ≥ m, Metric.ediam s ≤ rad p n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hs
    | succ n hn ih =>
      have strict : Metric.ediam s < rad p n := by
        by_contra! h'
        have r := mass_at_level hp G (hm n hn).2 (hm n hn).1 s ih
        exact not_le_of_gt h (r.trans (ENNReal.rpow_le_rpow h' hd.le))
      exact Metric.ediam_le fun x hx y hy =>
        strict_view G n x y (lt_of_le_of_lt (Metric.edist_le_ediam_of_mem hx hy) strict)
  have lim : Tendsto (fun n => rad p n ^ d) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos hd, Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y:=d)).tendsto 0).comp (rad_tends p)
  have r : Measure.haarMeasure (whole G) s ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    exact (eventually_ge_atTop m).mono fun n hn =>
      mass_at_level hp G (hm n hn).2 (hm n hn).1 s (small n hn)
  exact not_le_of_gt h (r.trans bot_le)

theorem lower_dim (hp : Nat.Prime p) (G : Subgroup (W p)) [CompactSpace G] :
    ENNReal.ofReal (dimension G) ≤ dimH (Set.univ : Set G) := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  by_contra! l
  obtain ⟨d,h₁,h₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp l
  have hd : 0 < (d:ℝ) := by
    by_contra! h
    have e : d = 0 := le_antisymm (by exact_mod_cast h) bot_le
    subst d
    simp at h₁
  have hb : (d:ℝ) < dimension G := by
    rw [← ENNReal.ofReal_coe_nnreal] at h₂
    exact lt_of_not_ge fun le => not_le_of_gt h₂ (ENNReal.ofReal_le_ofReal le)
  have ht : ∀ᶠ n in atTop, (d:ℝ) < density G n :=
    eventually_lt_of_lt_liminf hb (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (density_nonneg G)))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.and (eventually_gt_atTop 0))
  have he := Measure.le_hausdorffMeasure (d:ℝ) (Measure.haarMeasure (whole G)) (rad p m)
    (rad_positive p m) (mass_bound hp G hd hm)
  have h3 := he Set.univ
  rw [whole_mass] at h3
  exact not_le_of_gt h₁ (le_dimH_of_hausdorffMeasure_ne_zero (lt_of_lt_of_le zero_lt_one h3).ne')

end Alternating

#print axioms Alternating.mass_at_level
#print axioms Alternating.mass_bound
#print axioms Alternating.lower_dim
