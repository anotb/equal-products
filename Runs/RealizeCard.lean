module

public import Runs.RealizeSchema
public import Mathlib.Tactic.FinCases

/-!
# The dimension of the ordinary label space

There are four distinguished digit strings, two strings per table cell
and three further scalar coordinates.
-/

@[expose] public section

namespace Consecutive.Realize

variable {L J T : ℕ} {len : Entry L J → ℕ}

def entryEquiv (L J : ℕ) : Entry L J ≃ Fin 4 ⊕ Bool × Cell L J where
  toFun
    | .Y => .inl 0
    | .D => .inl 1
    | .R => .inl 2
    | .S => .inl 3
    | .rem i => .inr (false, i)
    | .quo i => .inr (true, i)
  invFun
    | .inl i => ![Entry.Y, Entry.D, Entry.R, Entry.S] i
    | .inr (false, i) => .rem i
    | .inr (true, i) => .quo i
  left_inv e := by cases e <;> rfl
  right_inv j := by
    rcases j with i | ⟨b, i⟩
    · fin_cases i <;> rfl
    · cases b <;> rfl

def slotEquiv (len : Entry L J → ℕ) :
    Slot len ≃ Fin 3 ⊕ (Σ e, Fin (len e)) where
  toFun
    | .x => .inl 0
    | .unit => .inl 1
    | .radix => .inl 2
    | .digit e i => .inr ⟨e, i⟩
  invFun
    | .inl i => ![Slot.x, Slot.unit, Slot.radix] i
    | .inr ⟨e, i⟩ => .digit e i
  left_inv j := by cases j <;> rfl
  right_inv j := by
    rcases j with i | ⟨e, i⟩
    · fin_cases i <;> rfl
    · rfl

theorem entry_card (L J : ℕ) :
    Fintype.card (Entry L J) = 4 + 2 * ((L+1)*(J+1)) := by
  rw [Fintype.card_congr (entryEquiv L J)]
  simp [Cell]

theorem slot_card (len : Entry L J → ℕ) :
    Fintype.card (Slot len) = 3 + ∑ e, len e := by
  rw [Fintype.card_congr (slotEquiv len)]
  simp

theorem slot_card_le (hlen : ∀ e, len e ≤ T) :
    Fintype.card (Slot len) ≤ 3 + (4 + 2 * ((L+1)*(J+1))) * T := by
  rw [slot_card, ← entry_card, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun e _ => hlen e) _

end Consecutive.Realize
