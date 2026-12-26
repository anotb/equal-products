module

public import Runs.DetectFixedPair
public import Runs.WittRealize

/-!
# Explicit digit weights and codes for the fixed grid
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Five Six

variable {L J : ℕ} {len : Entry L J → ℕ} {wx ω rs qs : ℝ}

def slotWeight (len : Entry L J → ℕ) (wx ω : ℝ) : Slot len → ℝ
  | .x => wx
  | _ => ω

def rawWeight (len : Entry L J → ℕ) (wx ω : ℝ) : Six → ℝ :=
  six wx ω fun e => len e * ω

theorem digitPoly_deg (len : Entry L J → ℕ) (wx : ℝ) (ho : 0 ≤ ω) (e : Entry L J) :
    Deg (slotWeight len wx ω) (len e * ω) (digitPoly len e) := by
  apply Deg.sum
  intro i _
  have h1 : Deg (slotWeight len wx ω) ω (X (.digit e i) : MvPolynomial (Slot len) ℤ) :=
    Deg.X le_rfl
  have h2 : Deg (slotWeight len wx ω) ω (X .radix : MvPolynomial (Slot len) ℤ) :=
    Deg.X le_rfl
  apply (h1.mul (h2.pow i.val)).mono
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show i.val+1 ≤ len e from i.isLt)) ho
  simpa [add_mul, add_comm] using h

theorem rawWeight_nonneg (len : Entry L J → ℕ) (hx : 0 ≤ wx) (ho : 0 ≤ ω) :
    ∀ i, 0 ≤ rawWeight len wx ω i := by
  rintro (((_ | _) | _ | (_ | _)) | _)
  all_goals dsimp [rawWeight, six]
  all_goals positivity

theorem slotWeight_nonneg (len : Entry L J → ℕ) (hx : 0 ≤ wx) (ho : 0 ≤ ω) :
    ∀ i, 0 ≤ slotWeight len wx ω i := by
  intro i
  cases i <;> first | exact hx | exact ho

theorem code_of_slots (hx : 0 ≤ wx) (ho : 0 ≤ ω)
    (hr : ∀ i, len (.rem i) * ω ≤ rs) (hq : ∀ i, len (.quo i) * ω ≤ qs) :
    FixedCode (Q len) (fun i => digitPoly len (.rem i)) (fun i => digitPoly len (.quo i))
      .x .radix (Slot.digit .Y) (rawWeight len wx ω) (slotWeight len wx ω) ω rs qs := by
  refine ⟨rfl,rfl,by simp,fun i => by simp, rawWeight_nonneg len hx ho,
    slotWeight_nonneg len hx ho, ho, fun _ => le_rfl, ?_,
    fun i => (digitPoly_deg len wx ho _).mono (hr i),
    fun i => (digitPoly_deg len wx ho _).mono (hq i)⟩
  intro i
  cases i with
  | unit => exact Deg.X le_rfl
  | five i =>
    cases i with
    | coord i =>
      cases i
      · exact Deg.X le_rfl
      · exact digitPoly_deg len wx ho .Y
    | common => exact digitPoly_deg len wx ho .D
    | aux i =>
      cases i
      · exact digitPoly_deg len wx ho .R
      · exact digitPoly_deg len wx ho .S

variable {K : Type} [Field K] {p m : ℕ}

@[simp] theorem eval_digit_lift (z : Slot len → K) (e : Entry L J) :
    eval z (liftPoly K (digitPoly len e)) = unpack z e := by
  rw [liftPoly, eval_map, eval_digitPoly]

@[simp] theorem eval_Q_lift (z : Slot len → K) (j : Six) :
    eval z (liftPoly K (Q len j)) = decode z j := by
  rw [liftPoly, eval_map, eval_Q]

end Consecutive.Detect
