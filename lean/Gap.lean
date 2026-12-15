import Window
import Mathlib.Data.Fintype.Perm

/-! A finite order bound independent of the length m-d of the gap. -/
namespace Alternating
variable {p m n d l k : ℕ}

theorem earlier (G : Subgroup (W p)) (hm : m+1 ≤ n) :
    ∃ r : imageAt n G → Front p m,
      ∀ g u, take (m+1) (extend (g.val u)) = (r g).val (take (m+1) (extend u)) := by
  have lift (g : imageAt n G) : ∃ x : W p, level p n x = g.val := by
    obtain ⟨x,_,e⟩ := g.property
    exact ⟨x,e⟩
  choose t ht using lift
  refine ⟨fun g => ⟨level p (m+1) (t g),t g,Subgroup.mem_top _,rfl⟩, ?_⟩
  intro g u
  change take (m+1) (extend (g.val u)) = level p (m+1) (t g) (take (m+1) (extend u))
  rw [level_take, ← ht g,level_apply]
  apply previous (take_extend _)
  omega

abbrev SmallPerm (p d l : ℕ) := Equiv.Perm (Small p d l)
def slots (p d l : ℕ) := Nat.factorial (p^(d+1) * p^l)
def capacity (p d l k : ℕ) := slots p d l ^ (slots p d l ^ k)

theorem gap_bound [NeZero p] [Fact (1 < p)] {G : Subgroup (W p)}
    {b : ℕ → Bool} (hg : G ≤ colorGroup (paint p b)) (win : windows b d m l)
    (hk : Generated G k) :
    Nat.card (imageAt (m+l+1) G) ≤ p^(cost p (m+1)) * capacity p d l k := by
  classical
  obtain ⟨t,ht⟩ := hk
  obtain ⟨x,hx⟩ := inside_closure (ht (m+l+1))
  obtain ⟨r,hr⟩ := earlier (m:=m) (n:=m+l+1) G (by omega)
  have z : Nat.card (SmallPerm p d l) = slots p d l := by
    simp only [SmallPerm,Small,slots,Nat.card_eq_fintype_card,Fintype.card_perm,
      Fintype.card_prod,Word,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [← full_order,capacity,← z]
  apply pack (SmallPerm p d l) hx r
  intro g h e q
  apply Subtype.ext
  apply Equiv.ext
  intro u
  by_cases z : u 0 = 0
  · exact test_orbit u _ (small_orbits hg win u z) q
  · apply off_color hg win u z g h
    rw [hr g,hr h,e]

end Alternating

#print axioms Alternating.earlier
#print axioms Alternating.gap_bound
