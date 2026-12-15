import Digits

/-! Restriction to a finite level, its kernel and the topology. -/
namespace Alternating
variable {p : ℕ}

def readAt (n : ℕ) (g : W p) (u : Word p n) : Word p n := take n (g.val (extend u))

theorem read_take (n : ℕ) (g : W p) (x : Ray p) :
    readAt n g (take n x) = take n (g.val x) :=
  (prefix_iff g n _ _).mpr (take_extend _)

def level (p n : ℕ) : W p →* Equiv.Perm (Word p n) where
  toFun g := ⟨readAt n g,readAt n g⁻¹,
    (by
      intro u
      change readAt n g⁻¹ (take n (g.val (extend u))) = _
      rw [read_take]
      change take n (g.val⁻¹ (g.val (extend u))) = _
      simp),
    (by
      intro u
      change readAt n g (take n (g.val⁻¹ (extend u))) = _
      rw [read_take]
      simp)⟩
  map_one' := by
    apply Equiv.ext
    intro u
    change take n (extend u) = u
    exact take_extend u
  map_mul' a b := by
    apply Equiv.ext
    intro u
    exact (read_take n a (b.val (extend u))).symm

theorem level_apply (g : W p) (n : ℕ) (u : Word p n) :
    level p n g u = take n (g.val (extend u)) := rfl

theorem level_take (g : W p) (n : ℕ) (x : Ray p) :
    level p n g (take n x) = take n (g.val x) := read_take n g x

theorem level_eq {g h : W p} {n : ℕ} :
    level p n g = level p n h ↔ ∀ (x : Ray p) (i : ℕ), i < n → g.val x i = h.val x i := by
  constructor
  · intro e x i hi
    have a : level p n g (take n x) = level p n h (take n x) := by rw [e]
    rw [level_take,level_take] at a
    exact congrFun a ⟨i,hi⟩
  · intro e
    apply Equiv.ext
    intro u
    funext i
    exact e (extend u) i.val i.isLt

theorem level_digits {g h : W p} {n : ℕ} :
    level p n g = level p n h ↔ ∀ i < n, ∀ u, localDigit g i u = localDigit h i u := by
  rw [level_eq]
  constructor
  · intro e i hi u
    unfold localDigit
    rw [e _ _ hi]
  · intro e x i hi
    rw [action g x i, action h x i,e i hi]

abbrev imageAt (n : ℕ) (G : Subgroup (W p)) := G.map (level p n)

/-- Closed for the congruence topology, whose neighbourhoods are
specified by agreement at a single finite level. -/
def LevelClosed (G : Subgroup (W p)) : Prop :=
  ∀ g : W p, (∀ n, level p n g ∈ imageAt n G) → g ∈ G

/-- A common list of topological generators at every finite level. -/
def Generated (H : Subgroup (W p)) (k : ℕ) : Prop :=
  ∃ t : Fin k → H, ∀ n, imageAt n H =
    Subgroup.closure (Set.range (fun i => level p n (t i).val))

theorem digits_unique {g h : W p} (e : ∀ i u, localDigit g i u = localDigit h i u) :
    g = h := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  funext i
  rw [action, action h, e]

theorem word_count (p n : ℕ) : Nat.card (Word p n) = p^n := by
  simp [Word,Nat.card_fun,Nat.card_zmod]

end Alternating

#print axioms Alternating.read_take
#print axioms Alternating.level_apply
#print axioms Alternating.level_take
#print axioms Alternating.level_eq
#print axioms Alternating.level_digits
#print axioms Alternating.digits_unique
#print axioms Alternating.word_count
