import Restriction

/-! At digit i+1 only rays beginning with the chosen color c(i)
may move. The choice of a local translation remains free at every
allowed vertex. The action at the root itself is trivial. -/
namespace Alternating
variable {p : ℕ}

def allowed (c : ℕ → ZMod p) (g : W p) : Prop :=
  (∀ x, g.val x 0 = x 0) ∧
  ∀ x i, x 0 ≠ c i → g.val x (i+1) = x (i+1)

def colorGroup (c : ℕ → ZMod p) : Subgroup (W p) where
  carrier := {g | allowed c g}
  one_mem' := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    intro g h hg hh
    change allowed c g at hg
    change allowed c h at hh
    constructor
    · intro x
      change g.val (h.val x) 0 = _
      rw [hg.1,hh.1]
    · intro x i hx
      change g.val (h.val x) (i+1) = _
      rw [hg.2 _ i (by rwa [hh.1]),hh.2 _ i hx]
  inv_mem' := by
    intro g hg
    change allowed c g at hg
    have e (x : Ray p) : g.val⁻¹ x 0 = x 0 := by
      simpa using (hg.1 (g.val⁻¹ x)).symm
    refine ⟨e, ?_⟩
    intro x i hx
    have w := (hg.2 (g.val⁻¹ x) i (by rwa [e])).symm
    simpa using w

theorem color_closed (c : ℕ → ZMod p) : LevelClosed (colorGroup c) := by
  intro g hg
  constructor
  · intro x
    obtain ⟨h,hh,e⟩ := hg 1
    rw [← (level_eq.mp e) x 0 (by decide)]
    exact hh.1 x
  · intro x i hx
    obtain ⟨h,hh,e⟩ := hg (i+2)
    rw [← (level_eq.mp e) x (i+1) (by omega)]
    exact hh.2 x i hx

def join {i : ℕ} (a : ZMod p) (u : Word p i) : Word p (i+1) := Fin.cons a u
def tail {i : ℕ} (v : Word p (i+1)) : Word p i := fun j => v j.succ

@[simp] theorem join_zero {i : ℕ} (a : ZMod p) (u : Word p i) :
    join a u 0 = a := rfl

@[simp] theorem tail_join {i : ℕ} (a : ZMod p) (u : Word p i) :
    tail (join a u) = u := by
  funext j
  simp [tail,join]

theorem join_tail {i : ℕ} (u : Word p (i+1)) : join (u 0) (tail u) = u := by
  funext j
  refine Fin.cases ?_ ?_ j
  · exact join_zero _ _
  · intro k
    simp [tail,join]

def sparseLabels (c : ℕ → ZMod p) (d : Label p) : Label p
  | 0, _ => 0
  | i+1, u => if u 0 = c i then d i (tail u) else 0

theorem sparse_mem (c : ℕ → ZMod p) (d : Label p) :
    ofLabels (sparseLabels c d) ∈ colorGroup c := by
  constructor
  · intro x
    simp [ofLabels_apply,sparseLabels]
  · intro x i hx
    have hu : take (i+1) x 0 ≠ c i := hx
    simp only [ofLabels_apply,sparseLabels, ite_eq_right hu,zero_add]

theorem sparse_complete (c : ℕ → ZMod p) (g : W p) (h : g ∈ colorGroup c) :
    ∃ d, g = ofLabels (sparseLabels c d) := by
  refine ⟨fun i u => localDigit g (i+1) (join (c i) u), ?_⟩
  apply digits_unique
  intro i u
  rw [digit_encode]
  cases i with
  | zero => simp [localDigit,sparseLabels,h.1]
  | succ i =>
    simp only [sparseLabels]
    split
    · rename_i hu
      rw [← hu,join_tail]
    · rename_i hu
      have he : extend u 0 ≠ c i := by
        simpa [extend] using hu
      exact sub_eq_zero.mpr (h.2 (extend u) i he)

end Alternating

#print axioms Alternating.color_closed
#print axioms Alternating.join_zero
#print axioms Alternating.tail_join
#print axioms Alternating.join_tail
#print axioms Alternating.sparse_mem
#print axioms Alternating.sparse_complete
