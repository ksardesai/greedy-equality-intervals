import Greedy.Uniqueness
import Greedy.Threshold
import Greedy.Intervals
import Greedy.Runs

/-!
# Equality intervals for greedy sequences avoiding consecutive sums

The main theorem is Greedy.conjecture_2_18. The construction and uniqueness
proofs guarantee that the statement concerns the actual greedy sequence.
Positions in the note and the published conjecture start at 1. Internal
indices, including the argument to seq and the start argument to Maximal,
start at 0. Window lengths need no conversion.
-/
namespace Greedy

variable {m : Nat} {a : Nat → Nat}

theorem IsGreedy.threshold (g : IsGreedy m a) (hm : 3 ≤ m) :
    Threshold m a :=
  (g.laws hm).threshold

theorem IsGreedy.bounds (g : IsGreedy m a) (hm : 3 ≤ m) :
    Bounds m a :=
  (g.threshold hm).bounds hm

/-- In the original one-based convention, b_n is the sum of the m retained
    terms starting at position n. We only use this definition for positive n. -/
def forbiddenSum (m n : Nat) := win (seq m) (n-1) m

/-- The conjecture, for any function satisfying precisely the greedy rule. -/
theorem IsGreedy.equality_intervals (g : IsGreedy m a) (hm : 3 ≤ m)
    (n : Nat) (hn : 1 ≤ n) :
    win a (n-1) m = (m+1)*n ↔
      ∃ j, leftEnd m j ≤ n ∧ n ≤ rightEnd m j := by
  have e := thanh hm (g.threshold hm) (g.bounds hm) (n-1)
  rwa [Nat.sub_add_cancel hn] at e

/-- Hoàng Xuân Thanh, Greedy Sequences Avoiding Linear Expressions,
    Conjecture 2.18, p. 32. No properties of the sequence are assumed. -/
theorem conjecture_2_18 (m : Nat) (hm : 3 ≤ m) (n : Nat) (hn : 1 ≤ n) :
    forbiddenSum m n = (m+1)*n ↔
      ∃ j, leftEnd m j ≤ n ∧ n ≤ rightEnd m j :=
  (seq_greedy m hm).equality_intervals hm n hn

/-- The maximal intervals, including the checks at both boundaries. -/
theorem equality_runs (m : Nat) (hm : 3 ≤ m) (first len : Nat) :
    Maximal (fun i => win (seq m) i m = (m+1)*(i+1)) first len ↔
      ∃ j, first+1 = leftEnd m j ∧ len = m^(2*j+1) :=
  thanh_maximal hm (seq_laws m hm).threshold
    ((seq_laws m hm).threshold.bounds hm) first len

/-- Equation (1). The n-th comparison at threshold s is a one exactly
    on the second part of the j-th pair of runs for some j.
    The lengths of both parts are given by offset_step. -/
theorem all_thresholds (m : Nat) (hm : 3 ≤ m) (s : Nat) (hs : 1 ≤ s)
    (hs' : s < tri m) (n : Nat) (hn : 1 ≤ n) :
    forbiddenSum m n < (m+1)*n + s ↔
      ∃ j, offset m s (tri m-s) j + (tri m-s)*m^(2*j) < n ∧
        n ≤ offset m s (tri m-s) (j+1) := by
  have he := threshold_pattern (s := s) (t := tri m-s) hm
    (seq_laws m hm).threshold hs (by omega) (by omega) (n-1)
  unfold Below at he
  rw [Nat.sub_add_cancel hn] at he
  unfold forbiddenSum
  rw [he]
  constructor <;> rintro ⟨j, hl, hu⟩ <;> exact ⟨j, by omega, by omega⟩

/-- Equivalent natural-number formulation of the two-sided error bound. -/
theorem sum_bounds (m : Nat) (hm : 3 ≤ m) (n : Nat) (hn : 1 ≤ n) :
    (m+1)*n ≤ forbiddenSum m n ∧ forbiddenSum m n < (m+1)*n + tri m := by
  have hb := (seq_greedy m hm).bounds hm
  have he := And.intro (hb.lower (n-1)) (hb.upper (n-1))
  unfold Below at he
  rwa [Nat.sub_add_cancel hn] at he

theorem term_bound (m : Nat) (hm : 3 ≤ m) (i : Nat) :
    seq m i ≤ i+1+i/m :=
  upper_bound hm (seq_laws m hm) ((seq_greedy m hm).bounds hm) i

/-- Equation (4). For length at least m this characterizes both endpoints
    of every maximal run of retained terms that reach their upper bound. -/
theorem long_runs (m : Nat) (hm : 3 ≤ m) (first len : Nat) (hlen : m ≤ len) :
    Maximal (Hit m (seq m)) first len ↔
      ∃ j, first = offset m (tri m-1) 1 j ∧ len = m^(2*j)+m-1 := by
  have ht := (seq_laws m hm).threshold
  rw [maximal_hits hm (seq_laws m hm) (ht.bounds hm) first len hlen,
    maximal_windows hm ht]
  constructor <;> rintro ⟨j, hfirst, hlen'⟩ <;> exact ⟨j, hfirst, by omega⟩

/-- OEIS A394676. Both displayed endpoints are inclusive, one-based positions.
    The lower limit on len is essential because shorter runs can also occur. -/
theorem four_term_runs (first len : Nat) (hlen : 4 ≤ len) :
    Maximal (Hit 4 (seq 4)) first len ↔
      ∃ j, first + 1 = (7*16^j-2)/5 ∧ first + len = (12*16^j+8)/5 ∧
        len = 16^j+3 := by
  rw [long_runs 4 (by decide) first len hlen]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨j, four_endpoints j⟩
  · rintro ⟨j, hf, _, hl⟩
    obtain ⟨h₁, _, h₂⟩ := four_endpoints j
    exact ⟨j, by omega, by omega⟩

/-- Relate the recursive window sum to a standard library sum over
    precisely the indices 0, 1, ..., m-1 translated by start. -/
theorem win_eq_sum (a : Nat → Nat) (start m : Nat) :
    win a start m = ((List.range m).map (fun i => a (start+i))).sum := by
  induction m with
  | zero => simp [win]
  | succ m ih =>
    rw [win, ih, List.range_succ, List.map_append, List.sum_append]
    simp

/-- A direct statement in terms of the greedy specification and the usual
    finite sum. The sequence argument a uses a 0 = 1. The paper's n is
    one-based and the endpoints are inclusive. -/
theorem thanh_conjecture (m : Nat) (hm : 3 ≤ m) (a : Nat → Nat)
    (g : IsGreedy m a) (n : Nat) (hn : 1 ≤ n) :
    ((List.range m).map (fun i => a (n-1+i))).sum = (m+1)*n ↔
      ∃ j, leftEnd m j ≤ n ∧ n ≤ rightEnd m j := by
  rw [← win_eq_sum]
  exact g.equality_intervals hm n hn

/-- Index i in this predicate corresponds to term i+1 in OEIS A394676. -/
def OEISHit (i : Nat) := seq 4 i = (5*(i+1)-1)/4

theorem a394676_runs (first len : Nat) (hlen : 4 ≤ len) :
    Maximal OEISHit first len ↔
      ∃ j, first+1 = (7*16^j-2)/5 ∧ first+len = (12*16^j+8)/5 ∧
        len = 16^j + 3 := by
  have eq : OEISHit = Hit 4 (seq 4) := by
    funext i
    unfold OEISHit Hit
    rw [show (5*(i+1)-1)/4 = i+1+i/4 by omega]
  rw [eq]
  exact four_term_runs first len hlen

/-- At positions 358 through 616 inclusive the bound is attained.
    Position 357 just before and position 617 just after both fail.
    This is a deduction from the general theorem, with no sequence evaluation. -/
theorem corrected_run :
    (∀ n : Nat, 358 ≤ n → n ≤ 616 → seq 4 (n-1) = (5*n-1)/4) ∧
    seq 4 (357-1) ≠ (5*357-1)/4 ∧ seq 4 (617-1) ≠ (5*617-1)/4 := by
  have run : Maximal OEISHit 357 259 :=
    (a394676_runs 357 259 (by decide)).mpr ⟨2, by decide⟩
  obtain ⟨_, inside, left, right⟩ := run
  refine ⟨?_, left.resolve_left (by decide), right⟩
  intro n lo hi
  have e := inside (n-1) (by omega) (by omega)
  unfold OEISHit at e
  rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at e

end Greedy
