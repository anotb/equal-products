module

public import Runs.HighLabelsDigits
public import Runs.ProjMovingLabels

/-!
# Digit costs and the two coordinate projections
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open OAI.NumberTheory.ABC.Witt

instance instDecidableEqCol [DecidableEq ι] (len : Entry ι → ℕ) :
    DecidableEq (Col len) :=
  @instDecidableEqSum Bool (Option ((e : Entry ι) × Fin (len e))) _ inferInstance

def weights (len : Entry ι → ℕ) (c : Bool → ℝ) (ω : ℝ) : Col len → ℝ
  | .inl i => c i
  | .inr _ => ω

variable {len : Entry ι → ℕ} {c : Bool → ℝ} {ω : ℝ}

@[simp] theorem weights_axis (i : Bool) : weights len c ω (axis i) = c i := rfl

@[simp] theorem weights_radix : weights len c ω radix = ω := rfl

@[simp] theorem weights_digit (e : Entry ι) (i : Fin (len e)) :
    weights len c ω (digit e i) = ω := rfl

theorem weights_pos (hc : ∀ i, 0 < c i) (hω : 0 < ω) :
    ∀ i, 0 < weights len c ω i := by rintro (i|_); exact hc i; exact hω

theorem weights_le (hc : ∀ i, c i ≤ 1) (hω : ω ≤ 1) :
    ∀ i, weights len c ω i ≤ 1 := by rintro (i|_); exact hc i; exact hω

theorem readPoly_degree (hω : 0 ≤ ω) (e : Entry ι) :
    Deg (weights len c ω) (len e * ω) (readPoly len e) := by
  by_cases h : len e = 0
  · have : IsEmpty (Fin (len e)) := by rw [h]; infer_instance
    simpa only [readPoly, Detect.digits, Fintype.sum_empty] using
      (Deg.zero (w:=weights len c ω) (d:=len e*ω) (R:=ℤ))
  · refine (Detect.digits_weight (θ:=radix) (z:=digit e) (w:=weights len c ω)
      (a:=ω) (fun _ => le_rfl) le_rfl hω).mono ?_
    rw [Nat.cast_sub (by omega : 1 ≤ len e), Nat.cast_one, weights_radix]
    exact le_of_eq (by ring)

def fiveCosts (c : Bool → ℝ) (v : Entry ι → ℝ) : Five → ℝ
  | coord i => c i
  | common => v divSlot
  | aux i => v (auxSlot i)

theorem fivePoly_degree (v : Entry ι → ℝ) (hω : 0 ≤ ω)
    (hv : ∀ e, len e * ω ≤ v e) (i : Five) :
    Deg (weights len c ω) (fiveCosts c v i) (fivePoly len i) := by
  cases i
  · exact Deg.X le_rfl
  · exact (readPoly_degree hω divSlot).mono (hv _)
  · exact (readPoly_degree hω _).mono (hv _)

/-- Two spare digits above the limiting height. -/
def length (ω R : ℝ) := ⌈R / ω⌉₊ + 2

theorem length_pos (ω R : ℝ) : 0 < length ω R := by unfold length; omega

theorem length_cost (hω : 0 < ω) {R : ℝ} (hR : 0 ≤ R) :
    R + 2 * ω ≤ length ω R * ω ∧ length ω R * ω < R + 3 * ω := by
  have ha := (div_le_iff₀ hω).mp (Nat.le_ceil (R / ω))
  have hb := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hR hω.le)) hω
  rw [add_mul, div_mul_cancel₀ _ hω.ne'] at hb
  simp only [length, Nat.cast_add, Nat.cast_ofNat]
  constructor <;> linarith

abbrev Index (L J : ℕ) := Fin (L+1) × Fin (J+1)

def exponent (L J B B' : ℕ) (i : Index L J) (j : Bool) : ℕ :=
  if j then i.2.val * B' else i.1.val * B

def grid (L J k l b B B' : ℕ) (t : MvPolynomial Bool ℤ) : Data (Index L J) where
  k i := if i then l else k
  b := b
  e := exponent L J B B'
  t := t

def remPoly (K : Type) [Field K] (len : Entry ι → ℕ) (i : ι) :=
  Detect.liftPoly K (readPoly len (remSlot i))

def quoPoly (K : Type) [Field K] (len : Entry ι → ℕ) (i : ι) :=
  Detect.liftPoly K (readPoly len (quoSlot i))

theorem movingWeights (K : Type) [Field K] {L J nx ny : ℕ}
    {l : Entry (Index L J) → ℕ} {rx ry cr cq : ℝ} (v : Entry (Index L J) → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hω : 0 ≤ ω)
    (hv : ∀ e, l e * ω ≤ v e) (hr : ∀ i, v (remSlot i) ≤ cr)
    (hq : ∀ i, v (quoSlot i) ≤ cq) (hx : rx ≤ nx) (hy : ry ≤ ny) :
    Detect.MovingWeights (axis false) (axis true) (fivePoly l)
      (remPoly K l) (quoPoly K l) (weights l c ω) (fiveCosts c v) rx ry cr cq nx ny := by
  have hd : (axis false : Col l) ≠ axis true := by simp [axis]
  have hve (e : Entry (Index L J)) : 0 ≤ v e := (mul_nonneg (Nat.cast_nonneg _) hω).trans (hv e)
  refine ⟨hd, ?_, ?_, fivePoly_degree _ hω hv,
    Detect.AxisCosts.standard hd rfl rfl hx hy, ?_, ?_⟩
  · rintro (i|_); exact hc i; exact hω
  · rintro (i|_|i)
    · exact hc i
    · exact hve divSlot
    · exact hve (auxSlot i)
  · intro i
    exact ((readPoly_degree hω (remSlot i)).mono ((hv _).trans (hr i))).map (Int.castRingHom K)
  · intro i
    exact ((readPoly_degree hω (quoSlot i)).mono ((hv _).trans (hq i))).map (Int.castRingHom K)

end Consecutive.HighLabels
