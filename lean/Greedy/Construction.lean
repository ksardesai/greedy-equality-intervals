import Greedy.Base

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
