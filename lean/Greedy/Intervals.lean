import Greedy.Base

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
