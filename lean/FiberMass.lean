import CompactTree

/-! Counting the mass carried by a single fiber of a finite projection. -/
namespace Alternating
open MeasureTheory TopologicalSpace
open scoped ENNReal

theorem fiber_measure {G Q : Type*} [Group G] [Group Q] [MeasurableSpace G]
    [MeasurableMul G] [Finite Q] (μ : Measure G) [μ.IsMulLeftInvariant] (hm : μ Set.univ = 1)
    (π : G →* Q) (hs : Function.Surjective π) (meas : ∀ x, MeasurableSet (π ⁻¹' {x}))
    (x : Q) : μ (π ⁻¹' {x}) = (Nat.card Q : ℝ≥0∞)⁻¹ := by
  letI := Fintype.ofFinite Q
  have eq (y : Q) : μ (π ⁻¹' {y}) = μ (π ⁻¹' {x}) := by
    obtain ⟨g,hg⟩ := hs (x*y⁻¹)
    rw [← measure_preimage_mul μ g (π ⁻¹' {x})]
    congr 1
    ext u
    simp only [Set.mem_preimage,Set.mem_singleton_iff,map_mul,hg, mul_assoc]
    rw [mul_eq_left, inv_mul_eq_one]
    exact eq_comm
  have dis : Pairwise (Function.onFun Disjoint fun y => π ⁻¹' {y}) := by
    intro i j h
    exact Set.disjoint_left.mpr (fun _ h1 h2 => h ((Eq.symm h1).trans h2))
  have cover : (⋃ y, π ⁻¹' {y}) = Set.univ := by ext; simp
  have he := measure_iUnion (μ := μ) dis meas
  rw [cover,hm,tsum_fintype] at he
  apply ENNReal.eq_inv_of_mul_eq_one_left
  simpa only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    mul_comm] using he.symm

noncomputable def whole (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    PositiveCompacts G :=
  ⟨⟨Set.univ,isCompact_univ⟩,by change (interior (Set.univ : Set G)).Nonempty; simp⟩

theorem whole_mass (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    Measure.haarMeasure (whole G) Set.univ = 1 :=
  Measure.haarMeasure_self (K₀ := whole G)

end Alternating

#print axioms Alternating.fiber_measure
#print axioms Alternating.whole_mass
