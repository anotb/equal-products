module

public import Runs.RankSaving
public import OAI.NumberTheory.ABC.ScaleLogs

/-! The master scale of the OpenAI transport satisfies the tagged rank
inequalities. The proof uses only the lower bounds on S and n. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.ABC
open Real (exp log)

theorem of_scale (σ : OAI.NumberTheory.ABC.Scale) :
    Scale σ.n σ.beta σ.lam σ.kappa σ.B := by
  have hs := σ.S_pos
  have hs' := σ.one_le_S
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold OAI.NumberTheory.ABC.Scale.beta; positivity
  · unfold OAI.NumberTheory.ABC.Scale.lam; positivity
  · unfold OAI.NumberTheory.ABC.Scale.kappa; positivity
  · unfold OAI.NumberTheory.ABC.Scale.B; positivity
  · have he : σ.beta * (σ.kappa - σ.lam) = σ.S - 1 / σ.S ^ 15 := by
      unfold OAI.NumberTheory.ABC.Scale.beta OAI.NumberTheory.ABC.Scale.lam
        OAI.NumberTheory.ABC.Scale.kappa
      field_simp
    have hl : 1 / σ.S ^ 15 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hs') (by positivity)
    rw [he]
    linarith only [σ.hS,hl]
  · have he : σ.beta * σ.lam / 4 * (σ.n * σ.B) =
        σ.n * (σ.S ^ 185 / 4) := by
      unfold OAI.NumberTheory.ABC.Scale.beta OAI.NumberTheory.ABC.Scale.lam
        OAI.NumberTheory.ABC.Scale.B
      field_simp
    have hl : σ.S ≤ σ.S ^ 185 := le_self_pow₀ hs' (by norm_num)
    have he' : 10 ^ 10 ≤ σ.S ^ 185 := σ.hS.trans hl
    rw [he]
    linarith only [hn, mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg σ.n),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 576),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3))
        (Nat.cast_nonneg σ.n)]

end Consecutive.Rank
