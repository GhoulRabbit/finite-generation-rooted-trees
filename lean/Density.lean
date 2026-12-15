import Schedule
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp

/-! Dimension in the level filtration, via orders of the finite images. -/
namespace Alternating
open Filter Topology
variable {p : ℕ}

noncomputable def logOrder (H : Subgroup (W p)) (n : ℕ) :=
  Nat.log p (Nat.card (imageAt n H))

theorem order_exact [NeZero p] (hp : Nat.Prime p) (H : Subgroup (W p)) (n : ℕ) :
    Nat.card (imageAt n H) = p ^ logOrder H n ∧ logOrder H n ≤ cost p n := by
  have sub : imageAt n H ≤ imageAt n (⊤ : Subgroup (W p)) := Subgroup.map_mono le_top
  have h := Subgroup.card_dvd_of_le sub
  rw [full_order] at h
  obtain ⟨e,he,u⟩ := (Nat.dvd_prime_pow hp).mp h
  unfold logOrder
  rw [u,Nat.log_pow hp.one_lt]
  exact ⟨rfl,he⟩

noncomputable def density (H : Subgroup (W p)) (n : ℕ) : ℝ :=
  (logOrder H n : ℝ) / (cost p n : ℝ)

noncomputable def dimension (H : Subgroup (W p)) := liminf (density H) atTop

theorem density_nonneg (H : Subgroup (W p)) (n : ℕ) : 0 ≤ density H n := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem density_le [NeZero p] (hp : Nat.Prime p) (H : Subgroup (W p)) (n : ℕ) :
    density H n ≤ 1 := by
  have h : (logOrder H n : ℝ) ≤ (cost p n : ℝ) := by exact_mod_cast (order_exact hp H n).2
  exact div_le_one_of_le₀ h (Nat.cast_nonneg _)

theorem color_limit [NeZero p] (hp : Nat.Prime p) (c : ℕ → ZMod p) :
    Tendsto (density (colorGroup c)) atTop (𝓝 (1 / (p:ℝ))) := by
  have t : Tendsto (fun n => (cost p (n+1):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    exact_mod_cast (Nat.le_succ n).trans (cost_le hp.one_lt _)
  have h := ((tendsto_const_nhds (x:=(1 : ℝ))).sub (t.const_div_atTop 1)).div_const (p:ℝ)
  rw [sub_zero] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply h.congr'
  filter_upwards with n
  simp only [density,logOrder,color_order,Nat.log_pow hp.one_lt]
  have ppos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have cs : 0 < (cost p (n+1):ℝ) := by
    exact_mod_cast (Nat.succ_pos n).trans_le (cost_le hp.one_lt _)
  have identity : (cost p (n+1):ℝ) = (p:ℝ) * (cost p n:ℝ) + 1 := by
    exact_mod_cast cost_step p n
  field_simp
  nlinarith

theorem density_bound [NeZero p] [Fact (1 < p)] {H : Subgroup (W p)} {k i : ℕ}
    (hg : H ≤ colorGroup (paint p (schedule p))) (hk : Generated H k)
    (hi : k ≤ i+1) :
    density H (finish p (i+1)+1) ≤ 2 / (p:ℝ)^(i+1) := by
  have hp : 1 < p := Fact.out
  have t : 0 < cost p (finish p (i+1)+1) :=
    (Nat.succ_pos _).trans_le (cost_le hp _)
  unfold density
  rw [div_le_div_iff₀ (by exact_mod_cast t) (by positivity)]
  have h : logOrder H (finish p (i+1)+1) ≤ 2 * cost p (start p i + 1) :=
    uniform_window hg hk hi
  have b := cost_shift p (start p i+1) (i+1)
  rw [show start p i + 1 + (i + 1) = finish p (i+1) + 1 by rw [finish_next];omega] at b
  have natbd : logOrder H (finish p (i+1)+1) * p^(i+1) ≤ 2 * cost p (finish p (i+1)+1) := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [mul_assoc,mul_comm (cost _ _)]
    exact Nat.mul_le_mul_left _ b
  exact_mod_cast natbd

theorem zero_dim [NeZero p] (hp : Nat.Prime p) {H : Subgroup (W p)} {k : ℕ}
    (hg : H ≤ colorGroup (paint p (schedule p))) (hk : Generated H k) :
    dimension H = 0 := by
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  unfold dimension
  refine le_antisymm ?_ (le_liminf_of_le
    (isCoboundedUnder_ge_of_le _ (density_le hp H)) (Eventually.of_forall (density_nonneg H)))
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  have t := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < p by exact_mod_cast hp.one_lt)).const_div_atTop (2:ℝ)
  apply liminf_le_of_frequently_le _ (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (density_nonneg H)))
  rw [frequently_atTop]
  intro n
  obtain ⟨m,hm⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds ha))
  let i := m+n+k
  have hi : i+1 ≤ finish p (i+1) := (finish_inc p).id_le _
  exact ⟨finish p (i+1)+1, by omega, (density_bound hg hk (i:=i) (by unfold i;omega)).trans
    (hm (i+1) (by unfold i;omega)).le⟩

theorem counterexample (p : ℕ) (hp : Nat.Prime p) :
    ∃ G : Subgroup (W p), LevelClosed G ∧
      (∀ n, density G (n+1) = (cost p n : ℝ) / (cost p (n+1) : ℝ)) ∧
      Tendsto (density G) atTop (𝓝 (1 / (p:ℝ))) ∧
      dimension G = 1 / (p:ℝ) ∧
      ∀ (H : Subgroup (W p)), H ≤ G → ∀ k, Generated H k → dimension H = 0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let c := paint p (schedule p)
  have t := color_limit hp c
  have eq (n : ℕ) : density (colorGroup c) (n+1) = (cost p n : ℝ) / (cost p (n+1) : ℝ) := by
    rw [density,logOrder,color_order,Nat.log_pow hp.one_lt]
  exact ⟨colorGroup c,color_closed c,eq,t,t.liminf_eq,fun _ h _ w => zero_dim hp h w⟩

end Alternating

#print axioms Alternating.order_exact
#print axioms Alternating.density_nonneg
#print axioms Alternating.density_le
#print axioms Alternating.color_limit
#print axioms Alternating.density_bound
#print axioms Alternating.zero_dim
#print axioms Alternating.counterexample
