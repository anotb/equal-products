module

public import Runs.ElimFrameDef

/-! # Tables and raw bounds for the moving detector -/

public section
namespace Consecutive.Elim.Plan
open Real HighLabels Detect Final

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

lemma table_size {c z : ℕ} (hD : P.D ≤ k) (hc : 2*P.D*c ≤ z) :
    c*k < (z+1)*(k/P.D) := by
  have hd := P.table_pos
  have ht' : k < (k/P.D+1)*P.D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hh : k < 2*P.D*(k/P.D) := by
    have h1 : 1 ≤ k/P.D := Nat.div_pos hD hd
    have h2 := Nat.mul_le_mul_left P.D h1
    rw [mul_one] at h2
    rw [add_mul,one_mul,mul_comm (k/P.D)] at ht'
    rw [mul_assoc, two_mul]
    omega
  have hn : 0 < k/P.D := Nat.div_pos hD hd
  calc
    _ ≤ c*(2*P.D*(k/P.D)) := Nat.mul_le_mul_left c hh.le
    _ = 2*P.D*c*(k/P.D) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hc) hn

lemma table_weight (hx : 0 < x) (hM : 0 < M) (hX : k*log x ≤ U*M) :
    (↑(k/P.D : ℕ):ℝ) * log x ≤ P.g*M := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr P.table_pos : (0:ℝ) < P.D)
  rw [← mul_assoc, ← mul_assoc]
  exact ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le k P.D)
    (log_nonneg (Nat.one_le_cast.mpr hx))).trans hX).trans
    (mul_le_mul_of_nonneg_right P.table_cost hM.le)

lemma widths_le (P : Plan U γ) (k l : ℕ) (i : Bool) : P.widths k l i ≤ (P.table k l).k i := by
  cases i <;> exact Nat.div_le_self _ _

namespace Frame

variable (h : Frame P x k y l M ω E)
include h

lemma kpos : 0 < k := P.table_pos.trans_le h.tableX
lemma lpos : 0 < l := P.table_pos.trans_le h.tableY

lemma xb : (↑(k/P.D : ℕ):ℝ) * log x ≤ P.g*M :=
  table_weight (by have := h.sizeX; omega) h.mass h.upperX

lemma yb : (↑(l/P.D : ℕ):ℝ) * log y ≤ P.g*M :=
  table_weight (by have := h.sizeY; omega) h.mass h.upperY

lemma upperX' : k * axisCost x y M false ≤ U := by
  change k * (log x / M) ≤ U
  rw [← mul_div_assoc]
  exact (div_le_iff₀ h.mass).mpr h.upperX

lemma upperY' : l * axisCost x y M true ≤ U := by
  change l * (log y / M) ≤ U
  rw [← mul_div_assoc]
  exact (div_le_iff₀ h.mass).mpr h.upperY

end Frame

end Consecutive.Elim.Plan
