import LevelMass
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Level projections and the cost of one ball at a real exponent. -/
namespace Alternating
open Filter Topology MeasureTheory
open scoped ENNReal NNReal
attribute [local instance] treeMetric

noncomputable def rad (p n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (radius p n)

variable {p : ℕ} [Fact (1 < p)]
theorem rad_positive (p : ℕ) [Fact (1 < p)] (n : ℕ) : 0 < rad p n :=
  ENNReal.ofReal_pos.mpr (radius_pos p n)

theorem rad_tends (p : ℕ) [Fact (1 < p)] : Tendsto (rad p) atTop (𝓝 0) := by
  simpa only [ENNReal.ofReal_zero] using! (ENNReal.continuous_ofReal.tendsto 0).comp (radius_tendsto p)

theorem rad_power (p : ℕ) [Fact (1 < p)] (n : ℕ) (d : ℝ) :
    rad p n ^ d = ((p : ℝ≥0∞) ^ ((cost p n : ℝ) * d))⁻¹ := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one (Fact.out : 1 < p))
  rw [rad,radius, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos h,
    ENNReal.ofReal_natCast, ← ENNReal.rpow_natCast, ENNReal.inv_rpow,
    ENNReal.inv_rpow, ENNReal.rpow_natCast_mul, ENNReal.rpow_natCast]

theorem finiteView_iff (G : Subgroup (W p)) (n : ℕ) (x y : G) :
    edist x y ≤ rad p n ↔ finiteView G n x = finiteView G n y := by
  rw [Subtype.edist_eq,edist_dist,rad,ENNReal.ofReal_le_ofReal_iff (radius_pos p n).le]
  change treeDist x.val y.val ≤ radius p n ↔ _
  rw [dist_radius]
  exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

theorem strict_view (G : Subgroup (W p)) (n : ℕ) (x y : G)
    (h : edist x y < rad p n) : edist x y ≤ rad p (n+1) := by
  classical
  rw [finiteView_iff]
  apply Subtype.ext
  change level p (n+1) x.val = level p (n+1) y.val
  by_contra ne
  have e : x.val ≠ y.val := fun t => ne (congrArg _ t)
  have q := (radius_anti p).antitone (gap_min x.val y.val e ne)
  rw [Subtype.edist_eq,edist_dist] at h
  change ENNReal.ofReal (treeDist x.val y.val) < rad p n at h
  rw [treeDist,dite_eq_right e] at h
  exact not_le_of_gt h (ENNReal.ofReal_le_ofReal q)

variable [NeZero p]

omit [Fact (1 < p)] in
theorem log_card_view (hp : Nat.Prime p) (G : Subgroup (W p)) (n : ℕ) :
    (Nat.card (imageAt n G) : ℝ≥0∞) = (p : ℝ≥0∞) ^ (logOrder G n : ℝ) := by
  rw [(order_exact hp G n).1,Nat.cast_pow,ENNReal.rpow_natCast]

theorem lower_ball (hp : Nat.Prime p) (G : Subgroup (W p)) {n : ℕ} (hn : 0 < n) {d : ℝ}
    (hd : d < density G n) :
    (Nat.card (imageAt n G) : ℝ≥0∞)⁻¹ ≤ rad p n ^ d := by
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp.one_lt.le
  have hc : 0 < (cost p n : ℝ) := by exact_mod_cast hn.trans_le (cost_le hp.one_lt n)
  rw [log_card_view hp,rad_power,ENNReal.inv_le_inv,mul_comm]
  exact ENNReal.rpow_le_rpow_of_exponent_le hp' ((lt_div_iff₀ hc).mp hd).le

theorem upper_ball (hp : Nat.Prime p) (G : Subgroup (W p)) {n : ℕ} (hn : 0 < n) {d : ℝ}
    (hd : density G n < d) :
    (Nat.card (imageAt n G) : ℝ≥0∞) * rad p n ^ d ≤ 1 := by
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp.one_lt.le
  have hc : 0 < (cost p n : ℝ) := by exact_mod_cast hn.trans_le (cost_le hp.one_lt n)
  rw [log_card_view hp,rad_power,mul_comm (cost p n : ℝ)]
  have le := ENNReal.rpow_le_rpow_of_exponent_le hp' ((div_lt_iff₀ hc).mp hd).le
  exact (mul_le_mul' le le_rfl).trans (ENNReal.mul_inv_le_one _)

end Alternating

#print axioms Alternating.rad_positive
#print axioms Alternating.rad_tends
#print axioms Alternating.rad_power
#print axioms Alternating.finiteView_iff
#print axioms Alternating.strict_view
#print axioms Alternating.log_card_view
#print axioms Alternating.lower_ball
#print axioms Alternating.upper_ball
