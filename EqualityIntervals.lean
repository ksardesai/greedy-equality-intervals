import Std

/-!
# Equality intervals for greedy sequences avoiding consecutive sums

Single-file proof. Lean 4.29.0, standard library only.
Check it with: lean -DwarningAsError=true EqualityIntervals.lean

Hoàng Xuân Thanh, Greedy Sequences Avoiding Linear Expressions (December 2026)
Conjecture 2.18, page 32, https://doi.org/10.5281/zenodo.25204338
Related problem: https://oeis.org/A394676

Start at the final section for public statements, in particular
Greedy.thanh_conjecture, Greedy.conjecture_2_18 and Greedy.all_thresholds.
The final commands print all the main statements and their axioms.
-/

/-! ## Greedy/Base -/

/-! Definitions shared by the proof. A sequence `a` here has `a 0 = 1`.
An index `n` in Lean denotes position `n+1` in the note. All lengths are counts. -/
namespace Greedy

def win (a : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => win a n l + a (n+l)

def tri (m : Nat) : Nat := m * (m - 1) / 2

def eta (a : Nat → Nat) (n : Nat) := a n - (n+1)
def h (m : Nat) (a : Nat → Nat) (i : Nat) := win a i m - (i+1)

/-- This comparison does not require a truncated subtraction for the error. -/
def Below (m : Nat) (a : Nat → Nat) (s n : Nat) : Prop :=
  win a n m < (m+1)*(n+1) + s

def Forbidden (m : Nat) (a : Nat → Nat) (n x : Nat) : Prop :=
  ∃ i, i + m ≤ n + 1 ∧ win a i m = x

/-- After position n, take the least larger integer that is not yet forbidden. -/
structure IsGreedy (m : Nat) (a : Nat → Nat) : Prop where
  start : a 0 = 1
  inc : ∀ n, a n < a (n+1)
  keep : ∀ n, ¬ Forbidden m a n (a (n+1))
  skip : ∀ n x, a n < x → x < a (n+1) → Forbidden m a n x

structure Laws (m : Nat) (a : Nat → Nat) : Prop where
  pos : ∀ n, n+1 ≤ a n
  hpos : ∀ i, i+1 ≤ win a i m
  space : ∀ i, h m a i + (m-1) ≤ h m a (i+1)
  count : ∀ u i, eta a u ≤ i ↔ u < h m a i

structure Threshold (m : Nat) (a : Nat → Nat) : Prop where
  initial : ∀ s t, s + t = tri m → ∀ n, n < t → ¬ Below m a s n
  step : ∀ s t, s + t = tri m → ∀ k r, r < m →
    (Below m a s (t + m*k + r) ↔ ¬ Below m a t k)

structure Bounds (m : Nat) (a : Nat → Nat) : Prop where
  lower : ∀ n, (m+1)*(n+1) ≤ win a n m
  upper : ∀ n, Below m a (tri m) n

def Maximal (P : Nat → Prop) (first len : Nat) : Prop :=
  0 < len ∧ (∀ i, first ≤ i → i < first + len → P i) ∧
    (first = 0 ∨ ¬ P (first-1)) ∧ ¬ P (first+len)

def Hit (m : Nat) (a : Nat → Nat) (n : Nat) : Prop :=
  a n = n+1+n/m

/-- Starting position, counted from zero, of the j-th pair of blocks. -/
def offset (m s t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => (t + m*s) + m^2 * offset m s t j

end Greedy

/-! ## Greedy/Construction -/

/-!
An executable sequence and the proof that it implements the greedy rule.
Each step only has to check one sum. The index of that sum is the number of
integers already skipped. We prove this invariant without assuming the rule.
-/
namespace Greedy

/-- At stage n+1, skip the next candidate precisely if it equals the first
window sum not yet skipped. The guard checks that this window is already known. -/
def seq (m : Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let a := fun j => if _h : j ≤ n then seq m j else 0
    if eta a n + m ≤ n+1 ∧ win a (eta a n) m = a n + 1 then a n + 2 else a n + 1
termination_by n => n
decreasing_by omega

theorem win_agree {a b : Nat → Nat} {n k : Nat}
    (h : ∀ j, j < n+k → a j = b j) : win a n k = win b n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [win, win, ih (by intro j hj; exact h j (by omega)), h (n+k) (by omega)]

theorem seq_zero (m : Nat) : seq m 0 = 1 := by rw [seq]

theorem seq_step (m n : Nat) :
    seq m (n+1) =
    if eta (seq m) n + m ≤ n+1 ∧ win (seq m) (eta (seq m) n) m = seq m n + 1
    then seq m n + 2 else seq m n + 1 := by
  rw [seq]
  let a := fun j => if j ≤ n then seq m j else 0
  have ha : ∀ j, j ≤ n → a j = seq m j := by
    intro j hj
    simp [a, hj]
  have he : eta a n = eta (seq m) n := by rw [eta, eta, ha n (by omega)]
  change (if eta a n + m ≤ n+1 ∧ win a (eta a n) m = a n + 1 then a n + 2 else a n + 1) = _
  rw [he, ha n (by omega)]
  by_cases h : eta (seq m) n + m ≤ n+1
  · rw [win_agree (b := seq m) (n := eta (seq m) n) (k := m)
          (by intro j hj; exact ha j (by omega))]
  · simp [h]

private theorem seq_inc (m n : Nat) : seq m n < seq m (n+1) := by
  rw [seq_step]
  split <;> omega

private theorem seq_pos (m n : Nat) : n+1 ≤ seq m n := by
  induction n with
  | zero => simp [seq_zero]
  | succ n ih =>
    have := seq_inc m n
    omega

private theorem seq_mono (m i j : Nat) (hij : i ≤ j) :
    seq m i ≤ seq m j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases hh : i = j+1
    · simp [hh]
    · have := ih (by omega)
      have := seq_inc m j
      omega

private theorem win_space (m i l : Nat) :
    win (seq m) i l + l ≤ win (seq m) (i+1) l := by
  induction l with
  | zero => simp [win]
  | succ l ih =>
    have hh := seq_inc m (i+l)
    rw [win, win, show i+1+l = i+l+1 by omega]
    omega

private theorem win_last (m i : Nat) (hm : 3 ≤ m) :
    seq m (i+(m-1)) < win (seq m) i m := by
  have aux (k : Nat) (hk : 1 ≤ k) : seq m (i+k) < win (seq m) i (k+1) := by
    cases k with
    | zero => omega
    | succ k =>
      rw [win, win]
      have := seq_pos m (i+k)
      omega
  have hh := aux (m-1) (by omega)
  rwa [show m-1+1 = m by omega] at hh

private theorem win_ready (m i n : Nat) (hm : 3 ≤ m)
    (he : win (seq m) i m = seq m n + 1) : i+m ≤ n+1 := by
  by_cases h' : i+m ≤ n+1
  · exact h'
  · have := seq_mono m (n+1) (i+(m-1)) (by omega)
    have := seq_inc m n
    have := win_last m i hm
    omega

/-- At the time the n-th retained term is chosen (index n), precisely
the window sums with smaller indices than the skip count have been passed. -/
private theorem tracked (m : Nat) (hm : 3 ≤ m) (n : Nat) :
    seq m n < win (seq m) (eta (seq m) n) m ∧
    ∀ i, i < eta (seq m) n → win (seq m) i m < seq m n := by
  induction n with
  | zero =>
    have hl := win_last m 0 hm
    have hp := seq_pos m (0+(m-1))
    simp only [eta, seq_zero]
    constructor
    · change 1 < win (seq m) 0 m
      omega
    · intro i hi
      omega
  | succ n ih =>
    let k := eta (seq m) n
    have hp := seq_pos m n
    have hk : k + (n+1) = seq m n := by unfold k eta; omega
    have hstep := seq_step m n
    have hs := win_space m k m
    change seq m n < win (seq m) k m ∧ (∀ i, i < k → win (seq m) i m < seq m n) at ih
    by_cases he : win (seq m) k m = seq m n + 1
    · have hr := win_ready m k n hm he
      rw [if_pos ⟨hr, he⟩] at hstep
      have hh : eta (seq m) (n+1) = k + 1 := by unfold eta; omega
      rw [hh]
      refine ⟨by omega, ?_⟩
      intro i hi
      by_cases h' : i = k
      · rw [h']
        omega
      · have := ih.2 i (by omega)
        omega
    · rw [if_neg (fun h => he h.2)] at hstep
      have hh : eta (seq m) (n+1) = k := by unfold eta; omega
      rw [hh]
      refine ⟨by omega, ?_⟩
      intro i hi
      have := ih.2 i hi
      omega

private theorem win_growth (m : Nat) (hm : 3 ≤ m) (i j : Nat) (hij : i ≤ j) :
    win (seq m) i m + (j-i) ≤ win (seq m) j m := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases hh : i = j+1
    · simp [hh]
    · have := ih (by omega)
      have := win_space m j m
      omega

theorem seq_greedy (m : Nat) (hm : 3 ≤ m) : IsGreedy m (seq m) where
  start := seq_zero m
  inc := seq_inc m
  keep := by
    intro n he
    obtain ⟨i, _, hi⟩ := he
    have hw := tracked m hm (n+1)
    by_cases hj : i < eta (seq m) (n+1)
    · have := hw.2 i hj
      omega
    · have := win_growth m hm (eta (seq m) (n+1)) i (by omega)
      omega
  skip := by
    intro n x hx hy
    rw [seq_step] at hy
    split at hy
    · rename_i he
      exact ⟨eta (seq m) n, he.1, by have := he.2; omega⟩
    · omega

theorem seq_laws (m : Nat) (hm : 3 ≤ m) : Laws m (seq m) where
  pos := seq_pos m
  hpos := by
    intro i
    have := win_last m i hm
    have := seq_pos m (i+(m-1))
    omega
  space := by
    intro i
    have := win_last m i hm
    have := seq_pos m (i+(m-1))
    have := win_space m i m
    unfold h
    omega
  count := by
    intro u i
    have hw := tracked m hm u
    have hp := seq_pos m u
    have he : eta (seq m) u + (u+1) = seq m u := by unfold eta; omega
    unfold h
    constructor
    · intro hi
      have := win_growth m hm (eta (seq m) u) i hi
      omega
    · intro hu
      by_cases hi : i < eta (seq m) u
      · have := hw.2 (eta (seq m) u - 1) (by omega)
        have := win_growth m hm i (eta (seq m) u - 1) (by omega)
        omega
      · omega

end Greedy

/-! ## Greedy/Uniqueness -/

/-! The least-allowed-number rule determines the infinite sequence uniquely.
    This lets the conclusions apply to any implementation of the greedy rule. -/
namespace Greedy

variable {m : Nat} {a b : Nat → Nat}

private theorem agree_forbidden {n : Nat} (eq : ∀ i, i ≤ n → a i = b i)
    (x : Nat) : Forbidden m a n x ↔ Forbidden m b n x := by
  have same (i : Nat) (hi : i+m ≤ n+1) : win a i m = win b i m :=
    win_agree (fun j hj => eq j (by omega))
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, (same i hi).symm.trans hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, (same i hi).trans hx⟩

theorem IsGreedy.unique (ha : IsGreedy m a) (hb : IsGreedy m b) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ha.start.trans hb.start.symm
    | succ n =>
      have agree : ∀ i, i ≤ n → a i = b i := fun i hi => ih i (by omega)
      have prev := agree n (Nat.le_refl _)
      have ha' := ha.inc n
      have hb' := hb.inc n
      by_cases lt : a (n+1) < b (n+1)
      · have bad := hb.skip n (a (n+1)) (by omega) lt
        exact False.elim (ha.keep n ((agree_forbidden agree _).mpr bad))
      by_cases gt : b (n+1) < a (n+1)
      · have bad := ha.skip n (b (n+1)) (by omega) gt
        exact False.elim (hb.keep n ((agree_forbidden agree _).mp bad))
      omega

theorem greedy_exists_unique (m : Nat) (hm : 3 ≤ m) :
    ∃ a, IsGreedy m a ∧ ∀ b, IsGreedy m b → b = a :=
  ⟨seq m, seq_greedy m hm, fun _ hb => hb.unique (seq_greedy m hm)⟩

theorem IsGreedy.laws (ha : IsGreedy m a) (hm : 3 ≤ m) : Laws m a := by
  rw [ha.unique (seq_greedy m hm)]
  exact seq_laws m hm

end Greedy

/-! ## Greedy/Threshold -/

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

/-! ## Greedy/Intervals -/

/-! From the single comparison to the exact intervals.

Every block representation here is zero-based and half-open. The final statements about
Thanh's endpoints translate to the inclusive, one-based convention of the conjecture. -/

namespace Greedy

variable {m s t : Nat} {a : Nat → Nat}

private theorem flip (hm : 3 ≤ m) (ht : Threshold m a)
    (hst : s + t = tri m) (n : Nat) :
    Below m a s (t + n) ↔ ¬ Below m a t (n / m) := by
  have e := ht.step s t hst (n / m) (n % m) (Nat.mod_lt n (by omega))
  rwa [Nat.add_assoc, Nat.div_add_mod] at e

/-- Two flips give a prefix of length t + m*s, then m² copies of each old digit. -/
private theorem tail (hm : 3 ≤ m) (ht : Threshold m a)
    (hst : s + t = tri m) (n : Nat) :
    Below m a s (t + m*s + n) ↔ Below m a s (n / m^2) := by
  rw [Nat.add_assoc, flip hm ht hst, Nat.add_comm (m*s) n,
    Nat.add_mul_div_left _ _ (by omega), Nat.add_comm (n / m) s,
    flip hm ht (show t + s = tri m by omega), Nat.div_div_eq_div_mul, Nat.pow_two]
  unfold Below
  omega

private theorem head (hm : 3 ≤ m) (ht : Threshold m a)
    (hst : s + t = tri m) (n : Nat) (hn : n < t + m*s) :
    Below m a s n ↔ t ≤ n := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun hlt => ht.initial s t hst n hlt h)
  · intro h
    have hh : (n-t) / m < s := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
      omega
    have e := (flip hm ht hst (n-t)).mpr (ht.initial t s (by omega) _ hh)
    rwa [Nat.add_sub_of_le h] at e

/-- The j-th pair has t·m^(2j) zeroes followed by s·m^(2j+1) ones. -/
theorem offset_step (m s t j : Nat) :
    offset m s t (j+1) = offset m s t j + t*m^(2*j) + s*m^(2*j+1) := by
  induction j with
  | zero => simp [offset, Nat.mul_comm]
  | succ j ih =>
    have hj : m^(2*(j+1)) = m^2 * m^(2*j) := by
      rw [show 2*(j+1) = 2 + 2*j by omega, Nat.pow_add]
    rw [Nat.pow_succ m (2*j), offset.eq_2 m s t j] at ih
    rw [Nat.pow_succ m (2*(j+1)), hj, offset.eq_2 m s t (j+1), offset.eq_2 m s t j]
    grind

/-- Threshold comparison on each pair independently of any search for its index. -/
theorem pair_pattern (hm : 3 ≤ m) (ht : Threshold m a) (hst : s + t = tri m)
    (j n : Nat) (lo : offset m s t j ≤ n) (hi : n < offset m s t (j+1)) :
    Below m a s n ↔ offset m s t j + t*m^(2*j) ≤ n := by
  induction j generalizing n with
  | zero =>
    simp [offset] at hi ⊢
    exact head hm ht hst n hi
  | succ j ih =>
    have hq : 0 < m^2 := Nat.pow_pos (by omega)
    let x := n - (t + m*s)
    rw [offset.eq_2 m s t j] at lo
    rw [offset.eq_2 m s t (j+1)] at hi
    have hx : n = (t + m*s) + x := by unfold x; omega
    have l : offset m s t j ≤ x / m^2 := by
      rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm]
      omega
    have u : x / m^2 < offset m s t (j+1) := by
      rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm]
      omega
    have hj : t*m^(2*(j+1)) = (t*m^(2*j))*m^2 := by
      rw [show 2*(j+1) = 2*j + 2 by omega, Nat.pow_add, Nat.mul_assoc]
    rw [hx, tail hm ht hst, ih _ l u, Nat.le_div_iff_mul_le hq,
      Nat.add_mul, Nat.mul_comm (offset m s t j), hj, offset.eq_2 m s t j]
    omega

private theorem runs_cover (hm : 3 ≤ m) (hs : 0 < s) (t n : Nat) :
    ∃ j, offset m s t j ≤ n ∧ n < offset m s t (j+1) := by
  have inc (j : Nat) : offset m s t j < offset m s t (j+1) := by
    have : 0 < s*m^(2*j+1) := Nat.mul_pos hs (Nat.pow_pos (by omega))
    rw [offset_step]
    omega
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, inc 0⟩
  | succ n ih =>
    obtain ⟨j, hj, hj'⟩ := ih
    by_cases h : n+1 < offset m s t (j+1)
    · exact ⟨j, by omega, h⟩
    · exact ⟨j+1, by omega, by have := inc (j+1); omega⟩

/-- Formula (1): the set of all the one-digits. The next pair starts just past
the last one in the previous pair. See offset_step for both block lengths. -/
theorem threshold_pattern (hm : 3 ≤ m) (ht : Threshold m a)
    (hs : 0 < s) (_ht' : 0 < t) (hst : s + t = tri m) (n : Nat) :
    Below m a s n ↔ ∃ j, offset m s t j + t*m^(2*j) ≤ n ∧ n < offset m s t (j+1) := by
  constructor
  · obtain ⟨j, hj, hj'⟩ := runs_cover hm hs t n
    exact fun h => ⟨j, (pair_pattern hm ht hst j n hj hj').mp h, hj'⟩
  · rintro ⟨j, hj, hj'⟩
    exact (pair_pattern hm ht hst j n (by omega) hj').mpr hj

private theorem maximal_unique {P : Nat → Prop} {u v f g : Nat}
    (hu : Maximal P u f) (hv : Maximal P v g)
    (h₁ : v ≤ u) (h₂ : u < v+g) : u = v ∧ f = g := by
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hu
  obtain ⟨hv₁,hv₂,_,hv₄⟩ := hv
  have huv : u = v := by
    by_cases h : v < u
    · rcases hu₃ with h' | h'
      · omega
      · exact False.elim (h' (hv₂ (u-1) (by omega) (by omega)))
    · omega
  refine ⟨huv, ?_⟩
  by_cases h : g < f
  · exact False.elim (hv₄ (hu₂ (v+g) (by omega) (by omega)))
  by_cases h' : f < g
  · exact False.elim (hu₄ (hv₂ (u+f) (by omega) (by omega)))
  omega

/-- The zero blocks, including the left and right maximality checks. -/
theorem maximal_zeros (hm : 3 ≤ m) (ht : Threshold m a)
    (hs : 0 < s) (ht' : 0 < t) (hst : s + t = tri m) (first len : Nat) :
    Maximal (fun n => ¬ Below m a s n) first len ↔
      ∃ j, first = offset m s t j ∧ len = t*m^(2*j) := by
  have canonical (j : Nat) :
      Maximal (fun n => ¬ Below m a s n) (offset m s t j) (t*m^(2*j)) := by
    have h₀ : 0 < t*m^(2*j) := Nat.mul_pos ht' (Nat.pow_pos (by omega))
    have h₁ : 0 < s*m^(2*j+1) := Nat.mul_pos hs (Nat.pow_pos (by omega))
    have e := offset_step m s t j
    refine ⟨h₀, ?_, ?_, ?_⟩
    · intro n h h' hn
      have := (pair_pattern hm ht hst j n h (by omega)).mp hn
      omega
    · cases j with
      | zero => exact Or.inl rfl
      | succ k =>
        have h₂ : 0 < s*m^(2*k+1) := Nat.mul_pos hs (Nat.pow_pos (by omega))
        have e' := offset_step m s t k
        right
        exact fun h => h ((pair_pattern hm ht hst k _ (by omega) (by omega)).mpr (by omega))
    · exact fun h => h ((pair_pattern hm ht hst j _ (by omega) (by omega)).mpr (by omega))
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := runs_cover hm hs t first
    have hh : first < offset m s t j + t*m^(2*j) := by
      apply Nat.lt_of_not_ge
      exact fun h' => h.2.1 first (Nat.le_refl _) (by have := h.1; omega)
        ((pair_pattern hm ht hst j first hj hj').mpr h')
    exact ⟨j, maximal_unique h (canonical j) hj hh⟩
  · rintro ⟨j, rfl, rfl⟩
    exact canonical j

/-- Maximal runs at an arbitrary positive threshold. -/
theorem maximal_ones (hm : 3 ≤ m) (ht : Threshold m a)
    (hs : 0 < s) (ht' : 0 < t) (hst : s + t = tri m) (first len : Nat) :
    Maximal (Below m a s) first len ↔
      ∃ j, first = offset m s t j + t*m^(2*j) ∧ len = s*m^(2*j+1) := by
  have canonical (j : Nat) :
      Maximal (Below m a s) (offset m s t j + t*m^(2*j)) (s*m^(2*j+1)) := by
    have h₀ : 0 < t*m^(2*j) := Nat.mul_pos ht' (Nat.pow_pos (by omega))
    have h₁ : 0 < s*m^(2*j+1) := Nat.mul_pos hs (Nat.pow_pos (by omega))
    have e := offset_step m s t j
    refine ⟨h₁, ?_, ?_, ?_⟩
    · intro n h h'
      exact (pair_pattern hm ht hst j n (by omega) (by omega)).mpr h
    · right
      intro h
      have := (pair_pattern hm ht hst j _ (by omega) (by omega)).mp h
      omega
    · intro h
      have h₂ : 0 < t*m^(2*(j+1)) := Nat.mul_pos ht' (Nat.pow_pos (by omega))
      have e' := offset_step m s t (j+1)
      have := (pair_pattern hm ht hst (j+1) _ (by omega) (by omega)).mp h
      omega
  constructor
  · intro h
    have hf := h.2.1 first (Nat.le_refl _) (by have := h.1; omega)
    obtain ⟨j, hj, hj'⟩ := (threshold_pattern hm ht hs ht' hst first).mp hf
    rw [offset_step] at hj'
    exact ⟨j, maximal_unique h (canonical j) hj hj'⟩
  · rintro ⟨j, rfl, rfl⟩
    exact canonical j

private theorem tri_large (hm : 3 ≤ m) : 3 ≤ tri m := by
  have := Nat.mul_le_mul hm (show 2 ≤ m-1 by omega)
  unfold tri
  omega

theorem maximal_windows (hm : 3 ≤ m) (ht : Threshold m a) (first len : Nat) :
    Maximal (fun n => ¬ Below m a (tri m - 1) n) first len ↔
      ∃ j, first = offset m (tri m-1) 1 j ∧ len = m^(2*j) := by
  have := tri_large hm
  simpa only [Nat.one_mul] using (maximal_zeros (s := tri m-1) (t := 1) hm ht
    (by omega) (by omega) (by omega) first len)

/-- Inclusive, one-based left endpoints in Conjecture 2.18. -/
def leftEnd (m : Nat) : Nat → Nat
  | 0 => tri m
  | j+1 => m^2 * leftEnd m j - tri m

/-- Inclusive, one-based right endpoints in Conjecture 2.18. -/
def rightEnd (m : Nat) : Nat → Nat
  | 0 => tri m + m - 1
  | j+1 => m^2 * rightEnd m j + (tri m + m - 1)

private theorem tri_double (m : Nat) : tri m + tri m + m = m^2 := by
  have even : m * (m-1) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases h : m % 2 = 0
    · rw [h]; simp
    · rw [show (m-1) % 2 = 0 by omega]; simp
  have e := Nat.div_add_mod (m * (m-1)) 2
  have h : m ≤ m*m := by
    by_cases hm : m = 0
    · omega
    · simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  unfold tri
  rw [Nat.pow_two]
  rw [even, Nat.mul_sub, Nat.mul_one] at e
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem leftEnd_offset (hm : 3 ≤ m) (j : Nat) :
    leftEnd m j = offset m 1 (tri m-1) j + (tri m-1)*m^(2*j) + 1 := by
  have hT := tri_large hm
  induction j with
  | zero =>
    simp [offset, leftEnd]
    omega
  | succ j ih =>
    have he := tri_double m
    have hj : (tri m-1)*m^(2*(j+1)) = m^2*((tri m-1)*m^(2*j)) := by
      rw [show 2*(j+1) = 2*j + 2 by omega, Nat.pow_add]
      ac_rfl
    rw [leftEnd.eq_2, ih, hj, offset.eq_2 m 1 (tri m-1) j,
      Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
    omega

theorem rightEnd_offset (hm : 3 ≤ m) (j : Nat) :
    rightEnd m j = offset m 1 (tri m-1) (j+1) := by
  have hT := tri_large hm
  induction j with
  | zero =>
    simp [rightEnd, offset]
    omega
  | succ j ih =>
    rw [rightEnd.eq_2, ih, offset.eq_2 m 1 (tri m-1) (j+1), Nat.mul_one]
    omega

theorem thanh_length (hm : 3 ≤ m) (j : Nat) :
    rightEnd m j + 1 = leftEnd m j + m^(2*j+1) := by
  rw [rightEnd_offset hm, leftEnd_offset hm, offset_step, Nat.one_mul]
  omega

private theorem equality_iff (hb : Bounds m a) (n : Nat) :
    win a n m = (m+1)*(n+1) ↔ Below m a 1 n := by
  have := hb.lower n
  unfold Below
  omega

/-- Conjecture 2.18, with positions n+1 indexed from one. -/
theorem thanh (hm : 3 ≤ m) (ht : Threshold m a) (hb : Bounds m a) (n : Nat) :
    win a n m = (m+1)*(n+1) ↔ ∃ j, leftEnd m j ≤ n+1 ∧ n+1 ≤ rightEnd m j := by
  have := tri_large hm
  rw [equality_iff hb, threshold_pattern (s := 1) (t := tri m - 1) hm ht
      (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨j, h, h'⟩
    refine ⟨j, ?_⟩
    rw [leftEnd_offset hm, rightEnd_offset hm]
    omega
  · rintro ⟨j, h, h'⟩
    rw [leftEnd_offset hm] at h
    rw [rightEnd_offset hm] at h'
    exact ⟨j, by omega, by omega⟩

/-- In particular all the intervals in the conjecture are maximal, and no other
maximal interval is possible. The position in the note is first + 1. -/
theorem thanh_maximal (hm : 3 ≤ m) (ht : Threshold m a) (hb : Bounds m a)
    (first len : Nat) :
    Maximal (fun n => win a n m = (m+1)*(n+1)) first len ↔
      ∃ j, first+1 = leftEnd m j ∧ len = m^(2*j+1) := by
  have he : (fun n => win a n m = (m+1)*(n+1)) = Below m a 1 :=
    funext fun n => propext (equality_iff hb n)
  have := tri_large hm
  rw [he, maximal_ones (s := 1) (t := tri m - 1) hm ht
      (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨j, h, h'⟩
    rw [Nat.one_mul] at h'
    refine ⟨j, ?_, h'⟩
    rw [leftEnd_offset hm, h]
  · rintro ⟨j, h, h'⟩
    rw [leftEnd_offset hm] at h
    exact ⟨j, by omega, by rwa [Nat.one_mul]⟩

end Greedy

/-! ## Greedy/Runs -/

/-! From the highest error level to maximal runs of individual equalities.
The first retained term has index zero. The bounds on the forbidden sums
are sufficient to transfer the result, with no assumptions on run lengths. -/

namespace Greedy

variable {m : Nat} {a : Nat → Nat}

/-- The upper bound on the retained terms, deduced from the lower bound
on the skipped numbers and the count of skips. -/
theorem upper_bound (hm : 3 ≤ m) (law : Laws m a) (b : Bounds m a) (n : Nat) :
    a n ≤ n+1+n/m := by
  have hn : n < (n/m+1)*m :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have he : eta a n ≤ n/m := by
    apply (law.count n (n/m)).mpr
    have hl := b.lower (n/m)
    rw [Nat.succ_mul, Nat.mul_comm m (n/m+1)] at hl
    unfold h
    omega
  unfold eta at he
  omega

private def boundTerm (m n : Nat) := n + 1 + n/m

private theorem slide_one (f : Nat → Nat) (n q : Nat) :
    win f (n+1) q + f n = win f n q + f (n+q) := by
  induction q with
  | zero => simp [win]
  | succ q ih =>
    rw [win, win, show n+1+q = n+(q+1) by omega]
    omega

private theorem first_bound_sum (m q : Nat) (hq : q ≤ m) :
    2 * win (boundTerm m) 0 q = q * (q+1) := by
  induction q with
  | zero => simp [win]
  | succ q ih =>
    have hyp := ih (by omega)
    have h0 : boundTerm m (0+q) = q+1 := by
      simp [boundTerm, Nat.div_eq_of_lt (show q < m from hq)]
    rw [win, h0, Nat.succ_mul q (q+1+1), Nat.mul_succ q (q+1)]
    omega

/-- The sum of a full window of upper bounds increases by m+1 at each shift. -/
private theorem bound_sum (hm : 3 ≤ m) (n : Nat) :
    win (boundTerm m) n m + 1 = (m+1)*(n+1) + tri m := by
  induction n with
  | zero =>
    have first := first_bound_sum m m (Nat.le_refl m)
    have hprev : m * (m-1) + m = m*m := by
      rw [← Nat.mul_succ, show (m-1).succ = m by omega]
    rw [Nat.mul_succ] at first
    rw [Nat.mul_one]
    unfold tri
    omega
  | succ n ih =>
    have hs := slide_one (boundTerm m) n m
    have hend : boundTerm m (n+m) = boundTerm m n + m + 1 := by
      unfold boundTerm
      rw [Nat.add_div_right n (show 0 < m by omega)]
      omega
    rw [hend] at hs
    rw [Nat.mul_succ (m+1) (n+1)]
    omega

private theorem sum_comparison {f g : Nat → Nat} (hle : ∀ i, f i ≤ g i) (n q : Nat) :
    win f n q ≤ win g n q ∧
    (win f n q = win g n q ↔ ∀ i, n ≤ i → i < n+q → f i = g i) := by
  induction q with
  | zero =>
    simp [win]
    intro i hi hl
    omega
  | succ q ih =>
    obtain ⟨prevLe, prevEq⟩ := ih
    have lastLe := hle (n+q)
    simp only [win]
    constructor
    · omega
    constructor
    · intro eqs i hi hu
      by_cases e : i = n+q
      · subst i
        omega
      · exact prevEq.mp (by omega) i hi (by omega)
    · intro hits
      have h1 := prevEq.mpr (fun i hi hu => hits i hi (by omega))
      have h2 := hits (n+q) (by omega) (by omega)
      omega

/-- Every term in a window hits the bound exactly when its sum has the
largest possible error. -/
theorem hits_iff (hm : 3 ≤ m) (law : Laws m a) (b : Bounds m a) (n : Nat) :
    (∀ i, n ≤ i → i < n+m → Hit m a i) ↔ ¬ Below m a (tri m - 1) n := by
  have hle : ∀ i, a i ≤ boundTerm m i := upper_bound hm law b
  have hh := sum_comparison hle n m
  change (∀ i, n ≤ i → i < n+m → a i = boundTerm m i) ↔ _
  rw [← hh.2]
  have hsum := bound_sum hm n
  have hb := b.upper n
  have hl := b.lower n
  unfold Below at *
  omega

/-- A run of length at least m contains exactly len+1-m overlapping
m-windows. The failing neighbors correspond in both directions. -/
private theorem maximal_window_transfer (P : Nat → Prop) (hm : 0 < m)
    (first len : Nat) (hlen : m ≤ len) :
    Maximal P first len ↔
      Maximal (fun n => ∀ i, n ≤ i → i < n+m → P i) first (len+1-m) := by
  constructor
  · rintro ⟨_, inside, left, right⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro n hn hu i hi hj
      exact inside i (by omega) (by omega)
    · rcases left with h | h
      · exact .inl h
      · exact .inr (fun hw => h (hw (first-1) (by omega) (by omega)))
    · intro hw
      exact right (hw (first+len) (by omega) (by omega))
  · rintro ⟨_, windows, left, right⟩
    have inside : ∀ i, first ≤ i → i < first+len → P i := by
      intro i hi hu
      by_cases h : i < first+len-m
      · exact windows i hi (by omega) i (by omega) (by omega)
      · exact windows (first+len-m) (by omega) (by omega) i (by omega) (by omega)
    refine ⟨by omega, inside, ?_, ?_⟩
    · by_cases hf : first = 0
      · exact .inl hf
      right
      intro hit
      apply left.resolve_left hf
      intro i hi hu
      by_cases he : i = first-1
      · exact he.symm ▸ hit
      · exact inside i (by omega) (by omega)
    · intro hit
      apply right
      intro i hi hu
      by_cases he : i = first+len
      · exact he.symm ▸ hit
      · exact inside i (by omega) (by omega)

theorem maximal_hits (hm : 3 ≤ m) (law : Laws m a) (b : Bounds m a)
    (first len : Nat) (hlen : m ≤ len) :
    Maximal (Hit m a) first len ↔
      Maximal (fun n => ¬ Below m a (tri m - 1) n) first (len+1-m) := by
  have eqp : (fun n => ∀ i, n ≤ i → i < n+m → Hit m a i) =
      (fun n => ¬ Below m a (tri m - 1) n) :=
    funext (fun n => propext (hits_iff hm law b n))
  rw [maximal_window_transfer (Hit m a) (show 0 < m by omega) first len hlen, eqp]

/-- Multiplication clears the geometric-series denominator without
introducing any rounding. -/
private theorem offset_product (hm : 3 ≤ m) (s t j : Nat) :
    offset m s t j * (m^2-1) + (t + m*s) = (t + m*s) * m^(2*j) := by
  have hq : 0 < m^2 := Nat.pow_pos (by omega)
  have hcancel : (t + m*s)*(m^2-1) + (t + m*s) = (t + m*s)*m^2 := by
    rw [← Nat.mul_succ, show Nat.succ (m^2-1) = m^2 by omega]
  rw [Nat.pow_mul]
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    rw [offset, Nat.add_mul (t + m*s), Nat.mul_assoc (m^2), Nat.add_right_comm,
        hcancel, Nat.mul_comm (t + m*s) (m^2), Nat.add_comm, ← Nat.mul_add, ih,
        Nat.pow_succ (m^2) j, Nat.mul_comm (m^2), Nat.mul_assoc]

theorem offset_closed (hm : 3 ≤ m) (s t j : Nat) :
    offset m s t j = (t + m*s) * (m^(2*j) - 1) / (m^2-1) := by
  have hq : 1 < m^2 := by
    rw [Nat.pow_two]
    have h := Nat.mul_le_mul hm hm
    omega
  have hp := offset_product hm s t j
  symm
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- For m = 4 these are the one-based start and end and the run length
in the corollary. -/
theorem four_endpoints (j : Nat) :
    offset 4 (tri 4 - 1) 1 j + 1 = (7*16^j-2)/5 ∧
    offset 4 (tri 4 - 1) 1 j + (4^(2*j)+4-1) = (12*16^j+8)/5 ∧
    4^(2*j)+4-1 = 16^j+3 := by
  have hp := offset_product (m := 4) (by decide) (tri 4 - 1) 1 j
  rw [Nat.pow_mul] at hp ⊢
  change offset 4 (tri 4 - 1) 1 j * 15 + 21 = 21 * 16^j at hp
  rw [show 4^2 = (16 : Nat) by decide]
  omega

end Greedy

/-! ## Greedy -/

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

/-! ## Audit -/

/-! Public theorem statements and their transitive dependencies on axioms. -/
#check Greedy.greedy_exists_unique
#check Greedy.thanh_conjecture
#check Greedy.conjecture_2_18
#check Greedy.thanh_length
#check Greedy.equality_runs
#check Greedy.sum_bounds
#check Greedy.all_thresholds
#check Greedy.term_bound
#check Greedy.long_runs
#check Greedy.a394676_runs
#check Greedy.corrected_run

#print axioms Greedy.greedy_exists_unique
#print axioms Greedy.seq_greedy
#print axioms Greedy.IsGreedy.unique
#print axioms Greedy.thanh_conjecture
#print axioms Greedy.conjecture_2_18
#print axioms Greedy.thanh_length
#print axioms Greedy.equality_runs
#print axioms Greedy.sum_bounds
#print axioms Greedy.all_thresholds
#print axioms Greedy.offset_step
#print axioms Greedy.offset_closed
#print axioms Greedy.term_bound
#print axioms Greedy.long_runs
#print axioms Greedy.a394676_runs
#print axioms Greedy.corrected_run
