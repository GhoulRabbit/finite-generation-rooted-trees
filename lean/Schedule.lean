import Gap
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
The schedule is deterministic. In the i-th distinguished window
all tuples of size at most i+1 are handled simultaneously.
-/
namespace Alternating

def finish (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => finish p i + capacity p (finish p i) (i+1) (i+1) + (i+1)

def start (p i : ℕ) := finish p i + capacity p (finish p i) (i+1) (i+1)

def schedule (p j : ℕ) := decide (∃ i : Fin (j+1), start p i ≤ j ∧ j < finish p (i.val+1))

theorem finish_next (p i : ℕ) : finish p (i+1) = start p i + (i+1) := by
  rw [finish,start]

theorem starts_later (p i : ℕ) : finish p i ≤ start p i := Nat.le_add_right _ _

theorem finish_inc (p : ℕ) : StrictMono (finish p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [finish_next]
  have := starts_later p i
  omega

theorem schedule_window (p i : ℕ) :
    windows (schedule p) (finish p i) (start p i) (i+1) := by
  have hm := (finish_inc p).monotone
  refine ⟨starts_later p i, ?_, ?_⟩
  · intro j a b
    unfold schedule
    apply decide_eq_false
    rintro ⟨t,c,d⟩
    by_cases u : t.val < i
    · have := hm (show t.val+1 ≤ i from u)
      omega
    by_cases v : t.val = i
    · rw [v] at c
      omega
    have h := hm (show i+1 ≤ t.val by omega)
    have := starts_later p t.val
    rw [finish_next] at h
    omega
  · intro j a b
    have hili : i ≤ finish p i := (finish_inc p).id_le i
    have := starts_later p i
    unfold schedule
    apply decide_eq_true
    refine ⟨⟨i,by omega⟩,a,?_⟩
    exact (finish_next p i).symm ▸ b

theorem capacity_le {p i k : ℕ} (h : k ≤ i+1) :
    capacity p (finish p i) (i+1) k ≤ start p i := by
  let a := slots p (finish p i) (i+1)
  have ha : 0 < a := Nat.factorial_pos _
  have h1 := Nat.pow_le_pow_right ha (Nat.pow_le_pow_right ha h)
  exact le_trans h1 (Nat.le_add_left _ _)

theorem cost_step (p m : ℕ) : cost p (m+1) = p * cost p m + 1 := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    have aux (n : ℕ) : cost p (n+1) = cost p n + p^n := Finset.sum_range_succ _ n
    rw [aux (m+1)]
    nth_rw 1 [ih]
    rw [aux m,pow_succ]
    ring

theorem cost_le {p : ℕ} (hp : 1 < p) (m : ℕ) : m ≤ cost p m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [cost_step]
    have : cost p m ≤ p * cost p m := by
      simpa using Nat.mul_le_mul_right (cost p m) (show 1 ≤ p by omega)
    omega

theorem cost_shift (p m l : ℕ) : p^l * cost p m ≤ cost p (m+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, cost_step]
    exact (Nat.mul_le_mul_left p ih).trans (Nat.le_add_right _ _)

theorem uniform_window {p : ℕ} [NeZero p] [Fact (1 < p)] {G : Subgroup (W p)} {i k : ℕ}
    (hg : G ≤ colorGroup (paint p (schedule p))) (hk : Generated G k) (hi : k ≤ i+1) :
    Nat.log p (Nat.card (imageAt (finish p (i+1)+1) G)) ≤ 2 * cost p (start p i + 1) := by
  have hp : 1 < p := Fact.out
  rw [finish_next]
  have bd := gap_bound hg (schedule_window p i) hk
  have upr : capacity p (finish p i) (i+1) k ≤ p ^ cost p (start p i + 1) :=
    (capacity_le hi).trans ((Nat.le_succ _).trans ((cost_le hp _).trans (Nat.lt_pow_self hp).le))
  have e := Nat.log_mono_right (b:=p) (bd.trans (Nat.mul_le_mul_left _ upr))
  rw [← pow_add,Nat.log_pow hp,← two_mul] at e
  exact e

end Alternating

#print axioms Alternating.finish_next
#print axioms Alternating.starts_later
#print axioms Alternating.finish_inc
#print axioms Alternating.schedule_window
#print axioms Alternating.capacity_le
#print axioms Alternating.cost_step
#print axioms Alternating.cost_le
#print axioms Alternating.cost_shift
#print axioms Alternating.uniform_window
