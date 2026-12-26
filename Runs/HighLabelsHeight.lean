module

public import Runs.HighLabelsSmall

/-!
# Every lifted digit and coordinate has small height
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real

variable {a : Data ι} {len : Entry ι → ℕ} {c : Bool → ℝ}
  {C r E ω : ℝ} {N : ℕ}

theorem digit_term (hN : (N:ℝ) ≤ exp r) (hr : 1 ≤ r)
    (hC : 1 ≤ C) {n : ℕ} (hn : (n:ℝ) ≤ C) :
    (n:ℝ) * (N:ℝ)^n ≤ exp (5*C*r) := by
  have h1 : (n:ℝ) ≤ exp n := by linarith only [add_one_le_exp (n:ℝ)]
  have h2 : 0 ≤ r := zero_le_one.trans hr
  have h3 : C ≤ C*r := by simpa using mul_le_mul_of_nonneg_left hr (zero_le_one.trans hC)
  refine (mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hN n) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [hn,h3,mul_le_mul_of_nonneg_right hn h2,hC]

namespace SmallLift

variable (s : SmallLift a c N r)
include s

theorem digit_cost (h : Bound a len c C) (x : Col len → ℤ) (e : Entry ι)
    (i : Fin (len e)) :
    |(a.lift N x (digit e i):ℝ)| + 1 ≤ exp ((5*C+3)*r) := by
  have : NeZero N := ⟨by have := s.large; omega⟩
  let D := readAll x divSlot
  let z' := fun j => multiple N D (raw x j)
  let v' := a.helper N (raw x) D
  have ht := (Nat.cast_le (α:=ℝ)).mpr
    (update_digit_le (N:=N) (x:=x) (z':=z') (v':=v') e i)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,natAbs_real] at ht
  have hu : (N:ℝ) ≤ exp (5*C*r) :=
    s.n_le.trans (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right h.one s.r_nonneg, s.r_nonneg]))
  have hv : |(v' e:ℝ)| ≤ exp (5*C*r) := s.entry_height h _ _ _
  have hn := digit_term s.n_le s.positive h.one (h.digits e)
  have he : 1 ≤ exp (5*C*r) := le_trans (by exact_mod_cast (show 1 ≤ N by
    have := s.large; omega)) hu
  have h4 : (4:ℝ) ≤ exp (3*r) := by linarith only [add_one_le_exp (3*r),s.positive]
  change |(update N x z' v' (digit e i):ℝ)| + 1 ≤ _
  rw [add_mul,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (exp_pos _).le)
  linarith only [ht,hu,hv,hn,he]

/-- The same logarithmic scale works on the two raw axes and on all
digits. The weights of the axes can be much smaller than the others. -/
theorem height (h : Bound a len c C) (hE : r ≤ E) (hω : (5*C+3)*r ≤ ω*E)
    (x : Col len → ℤ) (i : Col len) :
    |(a.lift N x i:ℝ)| + 1 ≤ exp (weights len c ω i * E) := by
  rcases i with i | _ | ⟨e,i⟩
  · exact (s.axis_height h _ _ i).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hE (h.axes i).le))
  · have : NeZero N := ⟨by have := s.large; omega⟩
    have h₁ : |(a.lift N x radix:ℝ)| ≤ exp r := (small_abs N (x radix)).trans s.n_le
    have h₂ := Real.one_le_exp s.r_nonneg
    have h₃ : (2:ℝ) ≤ exp r := by linarith only [Real.add_one_le_exp r,s.positive]
    have h₄ : exp r * exp r ≤ exp (ω*E) := by
      rw [← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right h.one s.r_nonneg,s.r_nonneg,hω]
    rw [weights_radix]
    exact le_trans (by linarith only [h₁,h₂]) ((mul_le_mul_of_nonneg_right h₃
      (exp_pos _).le).trans h₄)
  · exact (s.digit_cost h _ _ _).trans (exp_le_exp.mpr hω)

theorem tiny (h : Bound a len c C) (hE : r ≤ E) (hω : (5*C+3)*r ≤ ω*E)
    (hc : ∀ i, c i ≤ 1) (hw : ω ≤ 1)
    (x : Col len → ℤ) (i : Col len) : |(a.lift N x i:ℝ)| ≤ exp E := by
  apply le_trans (le_add_of_nonneg_right zero_le_one)
  apply (s.height h hE hω x i).trans (exp_le_exp.mpr ?_)
  exact mul_le_of_le_one_left (s.r_nonneg.trans hE) (weights_le hc hw _)

end SmallLift

end Consecutive.HighLabels
