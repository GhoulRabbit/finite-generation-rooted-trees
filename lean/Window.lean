import Packing

/-! The end of a long inactive stretch, followed by a block of l
active levels. The other color is fixed throughout the last l levels. -/
namespace Alternating

def paint (p : ℕ) (b : ℕ → Bool) : ℕ → ZMod p := fun i => if b i then 0 else 1
def windows (b : ℕ → Bool) (d m l : ℕ) : Prop :=
  d ≤ m ∧ (∀ j, d ≤ j → j < m → b j = false) ∧
    (∀ j, m ≤ j → j < m+l → b j = true)

variable {p d m l : ℕ} {b : ℕ → Bool}
abbrev Small (p d l : ℕ) := Word p (d+1) × Word p l
abbrev Front (p m : ℕ) := imageAt (m+1) (⊤ : Subgroup (W p))

def extract (p d m l : ℕ) (u : Word p (m+l+1)) : Small p d l :=
  (take (d+1) (extend u),fun j => u ⟨m+1+j.val,by omega⟩)

theorem extract_inj {u v : Word p (m+l+1)}
    (e : extract p d m l u = extract p d m l v)
    (gap : ∀ j (hj : j < m+l+1), d < j → j ≤ m → u ⟨j,hj⟩ = v ⟨j,hj⟩) :
    u = v := by
  funext j
  rcases j with ⟨j,hj⟩
  by_cases a : j ≤ d
  · have h : extend u j = extend v j := congrFun (congrArg Prod.fst e) ⟨j,by omega⟩
    simpa [extend,hj] using h
  by_cases b : j ≤ m
  · exact gap j hj (by omega) b
  obtain ⟨i,hi,eq⟩ : ∃ i, i < l ∧ j = m+1+i := ⟨j-(m+1),by omega,by omega⟩
  subst j
  exact congrFun (congrArg Prod.snd e) ⟨i,hi⟩

theorem frozen {G : Subgroup (W p)} (hg : G ≤ colorGroup (paint p b))
    (u : Word p (m+l+1)) (r : imageAt (m+l+1) G)
    (i : ℕ) (hi : i < m+l) (ha : u 0 ≠ paint p b i) :
    r.val u ⟨i+1,by omega⟩ = u ⟨i+1,by omega⟩ := by
  rcases r with ⟨_,g,h,rfl⟩
  have hx : extend u 0 ≠ paint p b i := by simpa [extend] using ha
  change g.val (extend u) (i+1) = _
  rw [(hg h).2 _ _ hx]
  simp [extend,hi]

theorem small_orbits [Fact (1 < p)] {G : Subgroup (W p)} (hg : G ≤ colorGroup (paint p b))
    (win : windows b d m l) (u : Word p (m+l+1)) (hu : u 0 = 0) :
    Function.Injective (fun v : MulAction.orbit (imageAt (m+l+1) G) u =>
      extract p d m l v.val) := by
  have fixed (r : imageAt (m+l+1) G) (i : ℕ) (h : i < m+l+1)
      (a : d < i) (q : i ≤ m) : (r • u) ⟨i,h⟩ = u ⟨i,h⟩ := by
    cases i with
    | zero => omega
    | succ j =>
      have nn : (0 : ZMod p) ≠ 1 := by
        have : 1 < p := Fact.out
        letI : Fact (1 < p) := ⟨this⟩
        exact zero_ne_one
      apply frozen hg _ _ j (by omega)
      rw [hu,paint,win.2.1 j (by omega) (by omega)]
      exact nn
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ e
  apply Subtype.ext
  apply extract_inj e
  intro i hi a q
  exact (fixed g i hi a q).trans (fixed h i hi a q).symm

theorem off_color {G : Subgroup (W p)} (hg : G ≤ colorGroup (paint p b))
    (win : windows b d m l) (u : Word p (m+l+1)) (hu : u 0 ≠ 0)
    (g h : imageAt (m+l+1) G) (e : take (m+1) (extend (g.val u)) =
        take (m+1) (extend (h.val u))) :
    g.val u = h.val u := by
  funext j
  rcases j with ⟨j,hj⟩
  by_cases a : j ≤ m
  · have eq : extend (g.val u) j = extend (h.val u) j := congrFun e ⟨j,by omega⟩
    simpa [extend,hj] using eq
  cases j with
  | zero => omega
  | succ i =>
    have hx : u 0 ≠ paint p b i := by simpa [paint,win.2.2 i (by omega) (by omega)] using hu
    exact (frozen hg u g i (by omega) hx).trans (frozen hg u h i (by omega) hx).symm

end Alternating

#print axioms Alternating.extract_inj
#print axioms Alternating.frozen
#print axioms Alternating.small_orbits
#print axioms Alternating.off_color
