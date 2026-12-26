module

public import Runs.HighLabelsPoints

/-!
# The amount of room required by the signed radix
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real

/-- The rectangle used for both evaluation vectors. -/
abbrev Rectangle (h : Bool → ℕ) := Fin (2*h false+1) × Fin (2*h true+1)

def offset (h : Bool → ℕ) (j : Rectangle h) (i : Bool) : ℤ :=
  ((if i then j.2.val else j.1.val : ℕ) : ℤ) - h i

theorem offset_bound (h : Bool → ℕ) (j : Rectangle h) (i : Bool) :
    |offset h j i| ≤ (h i : ℤ) := by
  have hx := j.1.isLt
  have hy := j.2.isLt
  cases i <;> simp only [offset, Bool.false_eq_true, ↓reduceIte, abs_le] <;> omega

theorem offset_injective (h : Bool → ℕ) : Function.Injective (offset h) := by
  intro a b e
  have hx := congrFun e false
  have hy := congrFun e true
  apply Prod.ext <;> apply Fin.ext
  · simpa [offset] using hx
  · simpa [offset] using hy

def base (ω M : ℝ) := ⌈exp (ω * M)⌉₊

theorem base_pos (ω M : ℝ) : 0 < base ω M := Nat.ceil_pos.mpr (exp_pos _)

variable {ω M E R : ℝ}

theorem base_cost (hw : 0 ≤ ω) (hM : 0 ≤ M) (hE : log 3 ≤ ω*E) :
    (base ω M : ℝ) + 1 ≤ exp (ω*(M+E)) := by
  have ha := Nat.ceil_lt_add_one (exp_pos (ω*M)).le
  have hb : (1:ℝ) ≤ exp (ω*M) := Real.one_le_exp (mul_nonneg hw hM)
  have hc := (log_le_iff_le_exp (by norm_num : (0:ℝ)<3)).mp hE
  rw [mul_add,exp_add]
  change (⌈exp (ω*M)⌉₊:ℝ)+1 ≤ _
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (exp_pos (ω*M)).le]

theorem digit_room (hw : 0 < ω) (hM : 0 < M) {n : ℕ}
    (hn : R + 2 * ω ≤ n * ω) {z : ℤ} (hz : |(z:ℝ)| ≤ exp ((R+ω)*M)) :
    z.natAbs < base ω M ^ n := by
  have hu : exp ((R+ω)*M) < exp ((n * ω)*M) := by
    exact exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) hM)
  rw [mul_assoc,exp_nat_mul] at hu
  have hv : exp (ω*M) ≤ (base ω M : ℝ) := Nat.le_ceil _
  have ht : |(z:ℝ)| < (base ω M : ℝ)^n :=
    hz.trans_lt (hu.trans_le (pow_le_pow_left₀ (exp_pos _).le hv _))
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at ht
  exact_mod_cast ht

theorem room (hw : 0 < ω) (hM : 0 < M) (hR : 0 ≤ R) {z : ℤ}
    (hz : |(z:ℝ)| ≤ exp ((R+ω)*M)) :
    z.natAbs < base ω M ^ length ω R :=
  digit_room hw hM (length_cost hw hR).1 hz

variable {Λ : Type} {a : Data ι} {len : Entry ι → ℕ}
  {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}
  {w : Bool → ℝ}

theorem Family.target_height (F : Family a len d X u (HighLabels.base ω M) x)
    (hw : 0 ≤ ω) (hM : 0 ≤ M) (hE : log 3 ≤ ω*E)
    (hx : ∀ l i, |(node X u l i : ℝ)|+1 ≤ exp (w i*(M+E)))
    (l : Λ) (i : Col len) :
    |(x l i:ℝ)|+1 ≤ exp (weights len w ω i * (M+E)) := by
  rcases i with i | _ | ⟨e,i⟩
  · change |(raw (x l) i:ℝ)|+1 ≤ exp (w i*(M+E))
    rw [F.coords]
    exact hx l i
  · change |(x l radix:ℝ)|+1 ≤ exp (ω*(M+E))
    rw [F.base,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact base_cost hw hM hE
  · refine le_trans ?_ (base_cost hw hM hE)
    apply add_le_add_left
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (F.size l e i).le

theorem Family.target_small {H K : ℝ} (F : Family a len d X u (HighLabels.base ω M) x)
    (hw : 0 ≤ ω) (hM : 0 ≤ M) (hE : log 3 ≤ ω*E)
    (hx : ∀ l i, |(node X u l i : ℝ)|+1 ≤ exp (w i*(M+E)))
    (h₁ : ∀ i, w i * (M+E) ≤ 2*H/K) (h₂ : ω*(M+E) ≤ 2*H/K)
    (l : Λ) (i : Col len) : |(x l i:ℝ)| ≤ exp (2*H/K) := by
  refine le_trans (le_add_of_nonneg_right zero_le_one)
    ((F.target_height hw hM hE hx l i).trans (exp_le_exp.mpr ?_))
  rcases i with i|_
  · exact h₁ i
  · exact h₂

end Consecutive.HighLabels
