import Greedy.Base

/-!
# The threshold comparison

For a zero-based window start n, the excess of its sum over (m+1)(n+1)
is T + (sum of skip counts) - (n+1). We avoid signed or truncated
subtraction in comparisons by putting n+1 on the other side.
-/

namespace Greedy

variable {m : Nat} {a : Nat → Nat}

private theorem tri_next (l : Nat) : tri (l+1) = tri l + l := by
  cases l with
  | zero => decide
  | succ k =>
    unfold tri
    simp only [Nat.add_sub_cancel, Nat.add_mul,
      Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Decompose each retained value into its position and the number of
    skipped integers below it, then sum over the window. -/
theorem Laws.sum_eta (law : Laws m a) (n l : Nat) :
    win a n l = l * (n+1) + tri l + win (eta a) n l := by
  induction l with
  | zero => simp [win, tri]
  | succ l ih =>
    simp only [win]
    rw [ih, tri_next, Nat.succ_mul]
    have hp := law.pos (n+l)
    unfold eta
    omega

private theorem window_upper {f : Nat → Nat} {n l k d : Nat}
    (small : ∀ i, i < l → i < d → f (n+i) ≤ k)
    (all : ∀ i, i < l → f (n+i) ≤ k+1) :
    win f n l ≤ l*k + (l-d) := by
  induction l with
  | zero => simp [win]
  | succ l ih =>
    have prev := ih (fun i hi => small i (by omega)) (fun i hi => all i (by omega))
    rw [win, Nat.succ_mul]
    by_cases hd : l < d
    · have := small l (by omega) hd
      omega
    · have := all l (by omega)
      omega

private theorem window_lower {f : Nat → Nat} {n l k d : Nat}
    (large : ∀ i, i < l → d ≤ i → k+1 ≤ f (n+i))
    (all : ∀ i, i < l → k ≤ f (n+i)) :
    l*k + (l-d) ≤ win f n l := by
  induction l with
  | zero => simp [win]
  | succ l ih =>
    have prev := ih (fun i hi => large i (by omega)) (fun i hi => all i (by omega))
    rw [win, Nat.succ_mul]
    by_cases hd : d ≤ l
    · have := large l (by omega) hd
      omega
    · have := all l (by omega)
      omega

/-- At the cut n+m-r, locate the skipped integer of index k.
    Its two neighbors are spaced far enough away to control the whole sum. -/
private theorem compare_counts (law : Laws m a) (n k r : Nat) (hr : r < m) :
    win (eta a) n m ≤ m*k + r ↔ n + m - r ≤ h m a k := by
  constructor
  · intro hsum
    apply Nat.le_of_not_gt
    intro early
    have lower : m*k + (m-(m-r-1)) ≤ win (eta a) n m := by
      apply window_lower
      · intro i hi hd
        have hn : ¬ eta a (n+i) ≤ k := fun p => by
          have := (law.count (n+i) k).mp p
          omega
        omega
      · intro i hi
        cases k with
        | zero => omega
        | succ j =>
          have hprev := law.space j
          have hn : ¬ eta a (n+i) ≤ j := fun p => by
            have := (law.count (n+i) j).mp p
            omega
          omega
    omega
  · intro late
    have upper : win (eta a) n m ≤ m*k + (m-(m-r)) := by
      apply window_upper
      · intro i hi hd
        apply (law.count (n+i) k).mpr
        omega
      · intro i hi
        apply (law.count (n+i) (k+1)).mpr
        have := law.space k
        omega
    omega

/-- One comparison at k determines all m comparisons in the shifted block
    t + m*k, ..., t + m*k + m - 1. -/
theorem Laws.threshold (law : Laws m a) : Threshold m a := by
  constructor
  · intro s t hst n hn
    unfold Below
    rw [law.sum_eta n m, Nat.add_mul, Nat.one_mul]
    omega
  · intro s t hst k r hr
    generalize hn : t + m*k + r = n
    have small : Below m a s n ↔ win (eta a) n m ≤ m*k+r := by
      unfold Below
      rw [law.sum_eta n m, Nat.add_mul, Nat.one_mul]
      omega
    rw [small, compare_counts law n k r hr]
    unfold h Below
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega

theorem tri_ge_three {m : Nat} (hm : 3 ≤ m) : 3 ≤ tri m := by
  have hmul := Nat.mul_le_mul hm (show 2 ≤ m - 1 by omega)
  unfold tri
  omega

/-- Invert the block decomposition. This form does not require index arithmetic
    by the caller. -/
theorem Threshold.at_index {m : Nat} {a : Nat → Nat} (th : Threshold m a)
    (hm : 3 ≤ m) {s t : Nat} (hst : s + t = tri m)
    {n : Nat} (hn : t ≤ n) :
    Below m a s n ↔ ¬ Below m a t ((n-t)/m) := by
  have hr := Nat.mod_lt (n-t) (show 0 < m by omega)
  have hs := th.step s t hst ((n-t)/m) ((n-t)%m) hr
  have hi := Nat.div_add_mod (n-t) m
  rw [show t + m*((n-t)/m) + (n-t)%m = n by omega] at hs
  exact hs

/-- The two extreme thresholds bound the error. For n = 0 the lower bound
    is established before the upper bound, which refers back to index zero. -/
theorem Threshold.bounds {m : Nat} {a : Nat → Nat} (th : Threshold m a)
    (hm : 3 ≤ m) : Bounds m a := by
  have H (n : Nat) : ¬ Below m a 0 n ∧ Below m a (tri m) n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hlo : ¬ Below m a 0 n := by
        by_cases hsmall : n < tri m
        · exact th.initial 0 (tri m) (by omega) n hsmall
        · have hp := tri_ge_three hm
          have hi := Nat.div_le_self (n - tri m) m
          have hu := (ih ((n-tri m)/m) (by omega)).2
          have he := th.at_index hm (show 0 + tri m = tri m by omega)
            (show tri m ≤ n by omega)
          exact fun hbad => he.mp hbad hu
      refine ⟨hlo, ?_⟩
      apply (th.at_index hm (show tri m + 0 = tri m by omega) (Nat.zero_le n)).mpr
      rw [Nat.sub_zero]
      cases n with
      | zero => rwa [Nat.zero_div]
      | succ k =>
        exact (ih ((k+1)/m) (Nat.div_lt_self (by omega) (by omega))).1
  constructor
  · intro n
    have := (H n).1
    unfold Below at this
    omega
  · intro n
    exact (H n).2

end Greedy
