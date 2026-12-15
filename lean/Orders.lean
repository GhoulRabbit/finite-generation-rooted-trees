import Color

/-! Exact finite orders for arbitrary color schedules. -/
namespace Alternating
variable {p n : ℕ}

abbrev Table (p n : ℕ) := (i : Fin n) → Word p i.val → ZMod p

def cost (p n : ℕ) := ∑ i ∈ Finset.range n, p^i

theorem table_size (p n : ℕ) [NeZero p] : Nat.card (Table p n) = p^(cost p n) := by
  unfold Table cost
  rw [Nat.card_pi]
  have fin (i : ℕ) : Nat.card (Fin i) = i := by simp
  simp only [Word,Nat.card_fun,fin,Nat.card_zmod]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => p^i)]

def fill (d : Table p n) : Label p :=
  fun i u => if h : i < n then d ⟨i,h⟩ u else 0

def topTable (n : ℕ) (d : Label p) : Table p n := fun i u => d i.val u

@[simp] theorem table_fill (d : Table p n) : topTable n (fill d) = d := by
  funext i u
  simp [topTable,fill,i.isLt]

theorem full_read {a b : Label p} :
    level p n (ofLabels a) = level p n (ofLabels b) ↔ topTable n a = topTable n b := by
  rw [level_digits]
  simp_rw [digit_encode]
  constructor
  · intro e
    funext i u
    exact e i.val i.isLt u
  · intro h i hi u
    exact congrFun (congrFun h ⟨i,hi⟩) u

theorem sparse_read (c : ℕ → ZMod p) {a b : Label p} :
    level p (n+1) (ofLabels (sparseLabels c a)) =
    level p (n+1) (ofLabels (sparseLabels c b)) ↔ topTable n a = topTable n b := by
  rw [level_digits]
  simp_rw [digit_encode]
  constructor
  · intro h
    funext i u
    have w := h (i.val+1) (by omega) (join (c i.val) u)
    simpa [sparseLabels, topTable] using w
  · intro h i hi u
    cases i with
    | zero => rfl
    | succ j =>
      have w : a j (tail u) = b j (tail u) :=
        congrFun (congrFun h ⟨j,by omega⟩) (tail u)
      simp only [sparseLabels,w]

theorem full_order (p n : ℕ) [NeZero p] :
    Nat.card (imageAt n (⊤ : Subgroup (W p))) = p^(cost p n) := by
  let f : Table p n → imageAt n (⊤ : Subgroup (W p)) :=
    fun d => ⟨level p n (ofLabels (fill d)), ofLabels (fill d), Subgroup.mem_top _,rfl⟩
  rw [← table_size, ← Nat.card_eq_of_bijective f (by
    constructor
    · intro d e he
      have t := full_read.mp (congrArg Subtype.val he)
      simpa using t
    · rintro ⟨_,g,_,rfl⟩
      have ed : g = ofLabels (localDigit g) := by
        apply digits_unique
        intro i u
        rw [digit_encode]
      refine ⟨topTable n (localDigit g), Subtype.ext ?_⟩
      change level p n (ofLabels _) = level p n g
      conv => rhs; rw [ed]
      exact full_read.mpr (table_fill _))]

theorem color_order [NeZero p] (c : ℕ → ZMod p) (n : ℕ) :
    Nat.card (imageAt (n+1) (colorGroup c)) = p^(cost p n) := by
  let f : Table p n → imageAt (n+1) (colorGroup c) :=
    fun d => ⟨level p (n+1) (ofLabels (sparseLabels c (fill d))),
      ofLabels (sparseLabels c (fill d)),sparse_mem _ _,rfl⟩
  rw [← table_size, ← Nat.card_eq_of_bijective f (by
    constructor
    · intro d e he
      have t := (sparse_read c).mp (congrArg Subtype.val he)
      simpa using t
    · rintro ⟨_,g,h,rfl⟩
      obtain ⟨d,rfl⟩ := sparse_complete c g h
      exact ⟨topTable n d,Subtype.ext ((sparse_read c).mpr (table_fill _))⟩)]

end Alternating

#print axioms Alternating.table_size
#print axioms Alternating.table_fill
#print axioms Alternating.full_read
#print axioms Alternating.sparse_read
#print axioms Alternating.full_order
#print axioms Alternating.color_order
