module

public import Runs.TransportReaders
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-! The archimedean cost of the complete channel product is the sum
of the one-channel budgets, uniformly over the whole label family. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Real OAI.NumberTheory.Transcendence.MatrixApprox

attribute [local instance] s_ne_zero

theorem allowance_eq (P : ProbeParameters) (T : ℕ) (i : P.I) :
    (P.σ.n : ℝ) * (2 * allowance P T i) = P.σ.zeta * height P T i / 4 := by
  have h : (P.σ.n : ℝ) ≠ 0 := (Nat.cast_pos.mpr P.σ.n_pos).ne'
  unfold allowance
  field_simp
  ring

variable {P : ProbeParameters} {T : ℕ}
    {K : Type} [Field K] [CharZero K]
    {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

theorem Readers.product_entry (r : Readers P T v E)
    (w : InfinitePlace K) (i : P.I) (l : P.Target) (x y : Fin P.σ.n → r.b.D) :
    w (((piKronecker (fun j => r.A.total i (l,j)) x y : 𝓞 K) : K)) ≤
      exp (P.σ.zeta * height P T i / 4) := by
  simp only [piKronecker_apply, map_prod]
  calc
    _ ≤ ∏ _j : Fin P.σ.n, exp (2 * allowance P T i) := by
      exact Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _)
        (fun j _ => r.A.entry i (l,j) w (x j) (y j))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul, allowance_eq]

end Consecutive.IntegerProxy.PrimeTransport
