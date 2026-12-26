module

public import Runs.HighLabelsTarget
public import Runs.CRTProbeNorm

/-!
# A uniform estimate on every auxiliary entry and divisor
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real IntegerProbe OAI.NumberTheory.ABC.Witt
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- A uniform ceiling on the dimension-free degree parameters.
The real number r bounds one auxiliary unit of logarithmic cost. -/
structure Bound (a : Data ι) (len : Entry ι → ℕ) (c : Bool → ℝ) (C : ℝ) : Prop where
  one : 1 ≤ C
  pos : ∀ i, 0 < a.k i
  axes : ∀ i, 0 < c i
  sides : ∀ i, (a.k i:ℝ)*c i ≤ C
  left : ∀ i, a.b + a.e i false*c false + a.e i true*c true ≤ C
  deg : Deg c C a.t
  digits : ∀ e, (len e:ℝ) ≤ C

structure SmallLift (a : Data ι) (c : Bool → ℝ) (N : ℕ) (r : ℝ) : Prop where
  large : 2 ≤ N
  widths : ∀ i, 2*a.k i ≤ N
  positive : 1 ≤ r
  log : Real.log N ≤ r
  small : ∀ i, 3*Real.log N ≤ c i * r
  coeff : ‖a.t‖ ≤ exp r

variable {a : Data ι} {len : Entry ι → ℕ} {c : Bool → ℝ}
  {C r E ω : ℝ} {N : ℕ}

theorem small_abs (N : ℕ) [NeZero N] (z : ℤ) : |(small N z:ℝ)| ≤ N := by
  rw [← natAbs_real]
  exact Nat.cast_le.mpr (small_lt _).le

theorem multiple_abs (N : ℕ) [NeZero N] (z D : ℤ) : |(multiple N D z:ℝ)| ≤ (N:ℝ)^2 := by
  rw [← natAbs_real,← Nat.cast_pow]
  exact Nat.cast_le.mpr (multiple_lt ..).le

namespace SmallLift

variable (s : SmallLift a c N r)
include s

theorem r_nonneg : 0 ≤ r := zero_le_one.trans s.positive

theorem n_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) s.large)

theorem n_le : (N : ℝ) ≤ exp r := (log_le_iff_le_exp s.n_pos).mp s.log

theorem axis_bound (D z : ℤ) (i : Bool) :
    |(multiple N D z:ℝ)| + 2*a.k i ≤ exp (c i*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast s.large
  have hw : 2*(a.k i:ℝ) ≤ N := by exact_mod_cast s.widths i
  refine le_trans (add_le_add (multiple_abs N z D) hw) (le_trans ?_ (exp_le_exp.mpr (s.small i)))
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, exp_nat_mul, exp_log s.n_pos]
  nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right hn s.n_pos.le, s.n_pos]

theorem axis_height (h : Bound a len c C) (D z : ℤ) (i : Bool) :
    |(multiple N D z:ℝ)| + 1 ≤ exp (c i*r) := by
  apply le_trans _ (s.axis_bound D z i)
  gcongr
  have := h.pos i
  exact_mod_cast (show 1 ≤ 2*a.k i by omega)

theorem t_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) :
    |(eval (fun j => multiple N D (z j)) a.t:ℝ)| ≤ exp (r + C*r) := by
  have hm := translate_coeff_bound
    (translate_bound h.deg s.r_nonneg (fun i => s.axis_height h D (z i) i) s.coeff) 0
  rw [← constantCoeff_translate]
  exact hm

theorem left_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) (i : ι) :
    |(a.left (fun j => multiple N D (z j)) (HighLabels.small N D) i:ℝ)| ≤ exp (C*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  have hz (j) : |(multiple N D (z j):ℝ)| ≤ exp (c j*r) :=
    (le_add_of_nonneg_right zero_le_one).trans (s.axis_height h _ _ _)
  have hd : ((D : ZMod N).val : ℝ) ≤ exp r :=
    (Nat.cast_le.mpr (ZMod.val_lt _).le).trans s.n_le
  refine (left_bound hd hz a i).trans (exp_le_exp.mpr ?_)
  convert mul_le_mul_of_nonneg_right (h.left i) s.r_nonneg using 1
  ring

theorem aux_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) (i : Bool) :
    |(a.helper N z D (auxSlot i):ℝ)| ≤ exp (5*C*r) := by
  apply (natAbs_mono (Int.natAbs_ediv_le_natAbs
    (block (WittGrid.inner (a.k i)) (multiple N D (z i))) (HighLabels.small N D))).trans
  apply (block_bound _ (s.axis_bound _ _ _)).trans (exp_le_exp.mpr ?_)
  have h1 := mul_le_mul_of_nonneg_left (h.sides i) (by norm_num : (0:ℝ) ≤ 5)
  have h2 := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ a.k i by exact_mod_cast h.pos i) (h.axes i).le
  linarith only [mul_le_mul_of_nonneg_right h1 s.r_nonneg,
    mul_le_mul_of_nonneg_right h2 s.r_nonneg]

theorem rem_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) (i : ι) :
    |(a.helper N z D (remSlot i):ℝ)| ≤ exp (5*C*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  have hc := mul_le_mul_of_nonneg_right h.one s.r_nonneg
  have hl := s.left_height h z D i
  have ht := mul_le_mul (s.t_height h z D)
    ((small_abs N (a.quot z D i)).trans s.n_le) (abs_nonneg _) (exp_pos _).le
  rw [← exp_add, ← abs_mul] at ht
  unfold Data.helper Data.fill
  rw [Int.cast_sub,Int.cast_mul]
  apply (abs_sub ..).trans
  refine (add_le_add hl ht).trans ?_
  have ha : exp (C*r) ≤ exp (r+C*r+r) :=
    exp_le_exp.mpr (by linarith only [s.r_nonneg])
  apply le_trans (add_le_add_left ha _)
  rw [← two_mul]
  have hb := (show (2:ℝ) ≤ exp r by linarith only [Real.add_one_le_exp r, s.positive])
  refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [hc,s.r_nonneg]

theorem entry_height (h : Bound a len c C) (z : Bool → ℤ) (D : ℤ) (e : Entry ι) :
    |(a.helper N z D e:ℝ)| ≤ exp (5*C*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  have hb : (N:ℝ) ≤ exp (5*C*r) :=
    s.n_le.trans (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h.one s.r_nonneg,
      s.r_nonneg]))
  rcases e with _|i|⟨i,j⟩
  · exact (small_abs N D).trans hb
  · exact s.aux_height h _ _ _
  · cases i
    · exact s.rem_height h _ _ _
    · exact (small_abs N _).trans hb

end SmallLift

end Consecutive.HighLabels
