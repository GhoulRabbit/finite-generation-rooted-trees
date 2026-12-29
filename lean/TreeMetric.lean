import Topology
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Group.Compact

/-! The level metric with the exact radii used for Hausdorff dimension. -/
namespace Alternating

open Filter Topology
variable {p : ℕ}

theorem restrict_equal (g h : W p) {m n : ℕ} (h1 : m ≤ n)
    (e : level p n g = level p n h) : level p m g = level p m h :=
  level_eq.mpr (fun x i hi => level_eq.mp e x i (lt_of_lt_of_le hi h1))

theorem level_separates (x y : W p) (h : x ≠ y) :
    ∃ n, level p (n+1) x ≠ level p (n+1) y := by
  by_contra! he
  exact h (digits_unique fun i u => level_digits.mp (he i) i (Nat.lt_succ_self _) u)

noncomputable def radius (p n : ℕ) := ((p : ℝ)⁻¹) ^ cost p n

noncomputable def gap (x y : W p) (h : x ≠ y) : ℕ := by
  classical
  exact Nat.find (level_separates x y h)

theorem gap_ne (x y : W p) (h : x ≠ y) :
    level p (gap x y h + 1) x ≠ level p (gap x y h + 1) y := by
  classical
  exact Nat.find_spec (level_separates x y h)

theorem gap_min (x y : W p) (h : x ≠ y) {n : ℕ}
    (b : level p (n+1) x ≠ level p (n+1) y) : gap x y h ≤ n := by
  classical
  exact Nat.find_min' (level_separates x y h) b

open scoped Classical in
noncomputable def treeDist (x y : W p) : ℝ :=
  if h : x = y then 0 else radius p (gap x y h)

variable [Fact (1 < p)]

theorem inv_lt_one : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
  exact_mod_cast (Fact.out : 1 < p))

theorem radius_pos (p : ℕ) [Fact (1 < p)] (n : ℕ) : 0 < radius p n := by
  have hp : 0 < p := lt_trans zero_lt_one Fact.out
  unfold radius
  positivity

theorem radius_tendsto (p : ℕ) [Fact (1 < p)] : Tendsto (radius p) atTop (𝓝 0) := by
  have h : Tendsto (cost p) atTop atTop :=
    tendsto_atTop_mono (cost_le Fact.out) tendsto_id
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one (p:=p))).comp h

theorem radius_anti (p : ℕ) [Fact (1 < p)] : StrictAnti (radius p) := by
  have hp : 0 < p := lt_trans zero_lt_one Fact.out
  apply strictAnti_nat_of_succ_lt
  intro n
  exact pow_lt_pow_right_of_lt_one₀ (by positivity) inv_lt_one (by
    simp only [cost,Finset.sum_range_succ]; exact Nat.lt_add_of_pos_right (pow_pos hp _))

omit [Fact (1 < p)] in
theorem identity_dist (x : W p) : treeDist x x = 0 := by simp [treeDist]

theorem dist_radius (x y : W p) (n : ℕ) :
    treeDist x y ≤ radius p n ↔ level p n x = level p n y := by
  classical
  by_cases h : x = y
  · subst y; simp [identity_dist,(radius_pos p n).le]
  rw [treeDist,dite_eq_right h]
  let t := gap x y h
  change radius p t ≤ radius p n ↔ _
  constructor
  · intro he
    have le : n ≤ t := le_of_not_gt (fun z => not_lt_of_ge he (radius_anti p z))
    by_contra hf
    cases n with
    | zero => exact hf (level_eq.mpr (by intros;omega))
    | succ n =>
      have z : t ≤ n := gap_min x y h hf
      omega
  · intro he
    have le : n ≤ t := by
      by_contra! hnt
      exact gap_ne x y h (restrict_equal x y hnt he)
    exact (radius_anti p).antitone le

theorem separation (x y : W p) (h : treeDist x y = 0) : x = y := by
  classical
  by_contra e
  rw [treeDist,dite_eq_right e] at h
  exact (radius_pos p _).ne' h

theorem dist_positive (x y : W p) : 0 ≤ treeDist x y := by
  unfold treeDist
  split
  · exact le_rfl
  · exact (radius_pos p _).le

theorem compare_dist (x y z w : W p) (h : ∀ n, level p n z = level p n w →
    level p n x = level p n y) : treeDist x y ≤ treeDist z w := by
  classical
  by_cases e : z = w
  · have t : x = y := digits_unique fun i u =>
      level_digits.mp (h (i+1) (e ▸ rfl)) i (Nat.lt_succ_self _) u
    rw [e,t,identity_dist,identity_dist]
  · let t := gap z w e
    have et : treeDist z w = radius p t := by rw [treeDist,dite_eq_right e]
    rw [et,dist_radius]
    exact h _ ((dist_radius _ _ _).mp et.le)

theorem symmetric_dist (x y : W p) : treeDist x y = treeDist y x :=
  le_antisymm (compare_dist _ _ _ _ fun _ e => e.symm) (compare_dist _ _ _ _ fun _ e => e.symm)

theorem sum_dist (x y z : W p) : treeDist x z ≤ treeDist x y + treeDist y z := by
  rcases le_total (treeDist x y) (treeDist y z) with h|h
  · apply le_trans _ (le_add_of_nonneg_left (dist_positive x y))
    apply compare_dist
    intro n e
    exact ((dist_radius x y n).mp (h.trans ((dist_radius y z n).mpr e))).trans e
  · apply le_trans _ (le_add_of_nonneg_right (dist_positive y z))
    apply compare_dist
    intro n e
    exact e.trans ((dist_radius y z n).mp (h.trans ((dist_radius x y n).mpr e)))

attribute [local instance] congruence discreteLevel discreteLevel'

omit [Fact (1 < p)] in
theorem level_nhds (x : W p) (s : Set (W p)) :
    s ∈ 𝓝 x ↔ ∃ n, ∀ y, level p n x = level p n y → y ∈ s := by
  have H : 𝓝 x = ⨅ n, 𝓟 {y | level p n y = level p n x} := by
    change @nhds _ (⨅ n, TopologicalSpace.induced (level p n) inferInstance) x = _
    rw [nhds_iInf]
    congr 1
    funext n
    rw [nhds_induced,nhds_discrete,Filter.comap_pure]
    rfl
  rw [H,Filter.mem_iInf_of_directed]
  · simp only [Filter.mem_principal,Set.subset_def,Set.mem_ofPred_eq]
    exact exists_congr (fun n => ⟨fun h y e => h y e.symm, fun h y e => h y e.symm⟩)
  · intro i j
    refine ⟨max i j,Filter.principal_mono.mpr ?_,Filter.principal_mono.mpr ?_⟩
    · exact fun y hy => restrict_equal y x (le_max_left _ _) hy
    · exact fun y hy => restrict_equal y x (le_max_right _ _) hy

@[instance_reducible] noncomputable def treeMetric (p : ℕ) [Fact (1 < p)] : MetricSpace (W p) :=
  MetricSpace.ofDistTopology treeDist identity_dist symmetric_dist sum_dist (by
    intro s
    rw [isOpen_iff_mem_nhds]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    rw [level_nhds]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨_,radius_pos p n,fun y hy => hn y ((dist_radius _ _ _).mp hy.le)⟩
    · rintro ⟨e,he,hh⟩
      obtain ⟨n,hn⟩ := ((radius_tendsto p).eventually (gt_mem_nhds he)).exists
      exact ⟨n,fun y hy => hh y (lt_of_le_of_lt ((dist_radius x y n).mpr hy) hn)⟩)
    separation

end Alternating

#print axioms Alternating.restrict_equal
#print axioms Alternating.level_separates
#print axioms Alternating.gap_ne
#print axioms Alternating.gap_min
#print axioms Alternating.inv_lt_one
#print axioms Alternating.radius_pos
#print axioms Alternating.radius_tendsto
#print axioms Alternating.radius_anti
#print axioms Alternating.identity_dist
#print axioms Alternating.dist_radius
#print axioms Alternating.separation
#print axioms Alternating.dist_positive
#print axioms Alternating.compare_dist
#print axioms Alternating.symmetric_dist
#print axioms Alternating.sum_dist
#print axioms Alternating.level_nhds
