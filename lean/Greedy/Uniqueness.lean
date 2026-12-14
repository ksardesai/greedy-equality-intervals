import Greedy.Construction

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
