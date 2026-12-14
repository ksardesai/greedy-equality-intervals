import Std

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
