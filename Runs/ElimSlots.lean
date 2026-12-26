module

public import Runs.ElimPlan

/-!
# Uniform digit budget for the long blocks
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan
open HighLabels Detect Final Real

variable {U γ d τ ω : ℝ} (P : Plan U γ)

/-- A bound for the combined scaled logarithms Δ+τ. -/
def G := P.b*(U+1) + Direction.cap P.e * (P.N:ℝ) * U

/-- The common bound for the quotient and two auxiliary heights. -/
def R₀ := P.G + 10*U + 2*((P.L:ℝ)+P.J)*P.g

def R := P.R₀ + 3

/-- d denotes log D divided by M. -/
def slotHeight (d τ : ℝ) : Entry (Index P.L P.J) → ℝ
  | none => d
  | some (.inl _) => P.R₀
  | some (.inr (false,_)) => τ
  | some (.inr (true,_)) => P.R₀

def len (d τ ω : ℝ) (i : Entry (Index P.L P.J)) : ℕ :=
  HighLabels.length ω (P.slotHeight d τ i)

def v (d τ ω : ℝ) (i : Entry (Index P.L P.J)) : ℝ := P.slotHeight d τ i + 3*ω

def lenCap (ω : ℝ) : ℕ := HighLabels.length ω P.R₀

lemma G_nonneg : 0 ≤ P.G := by
  have := P.U_pos
  unfold G
  positivity

lemma G_div : P.b*(U+1) ≤ P.G := by
  have := P.U_pos
  unfold G
  exact le_add_of_nonneg_right (by positivity)

lemma G_rem : Direction.cap P.e * (P.N:ℝ) * U ≤ P.G := by
  have := P.U_pos
  unfold G
  exact le_add_of_nonneg_left (by positivity)

lemma R₀_aux : 10*U ≤ P.R₀ := by
  have := P.saving
  unfold R₀
  exact le_trans (le_add_of_nonneg_left P.G_nonneg) (le_add_of_nonneg_right (by positivity))

lemma R₀_quo (hd : d ≤ U+1) :
    P.b*d + 2*((P.L:ℝ)+P.J)*P.g ≤ P.R₀ := by
  apply add_le_add_left
  exact ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans P.G_div).trans
    (le_add_of_nonneg_right (by have := P.U_pos; positivity))

lemma R₀_G : P.G ≤ P.R₀ := by
  have := P.saving
  have := P.U_pos
  unfold R₀
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma R₀_nonneg : 0 ≤ P.R₀ := P.G_nonneg.trans P.R₀_G

lemma R_nonneg : 0 ≤ P.R := add_nonneg P.R₀_nonneg (by norm_num)

lemma slot_nonneg (hd : 0 ≤ d) (hτ : 0 ≤ τ) (i : Entry (Index P.L P.J)) :
    0 ≤ P.slotHeight d τ i := by
  rcases i with _|i|⟨_ | _, j⟩
  · exact hd
  · exact P.R₀_nonneg
  · exact hτ
  · exact P.R₀_nonneg

lemma slot_upper (hd : d ≤ U+1) (hτ : τ ≤ P.G) (i : Entry (Index P.L P.J)) :
    P.slotHeight d τ i ≤ P.R₀ := by
  rcases i with _|i|⟨_ | _, j⟩
  · change d ≤ P.R₀
    linarith [P.R₀_aux,P.size]
  · exact le_rfl
  · exact hτ.trans P.R₀_G
  · exact le_rfl

lemma len_upper (hd : d ≤ U+1) (hτ : τ ≤ P.G) (hω : 0 ≤ ω)
    (i : Entry (Index P.L P.J)) : P.len d τ ω i ≤ P.lenCap ω := by
  unfold len lenCap HighLabels.length
  exact Nat.add_le_add_right (Nat.ceil_mono (div_le_div_of_nonneg_right (P.slot_upper hd hτ i) hω)) _

lemma len_pos (d τ ω : ℝ) (i : Entry (Index P.L P.J)) : 0 < P.len d τ ω i :=
  HighLabels.length_pos ..

lemma encoded (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hω : 0 < ω) (i : Entry (Index P.L P.J)) :
    P.len d τ ω i * ω ≤ P.v d τ ω i :=
  (HighLabels.length_cost hω (P.slot_nonneg hd hτ i)).2.le

lemma v_nonneg (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hω : 0 ≤ ω)
    (i : Entry (Index P.L P.J)) : 0 ≤ P.v d τ ω i :=
  add_nonneg (P.slot_nonneg hd hτ i) (by positivity)

lemma v_upper (hd : d ≤ U+1) (hτ : τ ≤ P.G) (hw : ω ≤ 1)
    (i : Entry (Index P.L P.J)) : P.v d τ ω i ≤ P.R :=
  add_le_add (P.slot_upper hd hτ i) (by linarith)

@[simp] lemma v_div (d τ ω : ℝ) : P.v d τ ω divSlot = d+3*ω := rfl
@[simp] lemma v_aux (d τ ω : ℝ) (i : Bool) : P.v d τ ω (auxSlot i) = P.R₀+3*ω := rfl
@[simp] lemma v_rem (d τ ω : ℝ) (i) : P.v d τ ω (remSlot i) = τ+3*ω := rfl
@[simp] lemma v_quo (d τ ω : ℝ) (i) : P.v d τ ω (quoSlot i) = P.R₀+3*ω := rfl

end Consecutive.Elim.Plan
