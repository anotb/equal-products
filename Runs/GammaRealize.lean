module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.PolynomialTranslates
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Realization
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Decoding

@[expose] public section

/-! Explicit finite packet existence for the central construction. -/

namespace Consecutive.Gamma

open OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

/-- Each position is its own block, so the jump is exactly the step. -/
def fullFlag (s : ℕ) : Shape s s := ⟨id, monotone_id, Function.surjective_id⟩

@[simp] theorem jump_fullFlag {s : ℕ} (u : Root s) : (fullFlag s).jump u = u.step := rfl

/-- Use OAI's actual orbit and frame at every prime. -/
theorem realize_packets {s t q : ℕ} [NeZero s] [NeZero t] (S : Shape s t) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/4) (hq : s^3 ≤ q) :
    ∃ P : Families s t, P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q := by
  have make (p : ℕ) [Fact p.Prime] :
      ∃ P : Packet (Reduct s t p) p, Supports S P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p S
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (make p).choose, fun p _ => (make p).choose_spec.1,
    fun p _ => (make p).choose_spec.2⟩

end Consecutive.Gamma
