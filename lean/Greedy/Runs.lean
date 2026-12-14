import Greedy.Base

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
