module

public import Runs.FibreEntryBound
public import Runs.CRTProbeBounds
public import Runs.DecodeReduction

/-!
# The simultaneous height saving for the fixed-length binomial probes

The ordinary prices are the same as in the integral-monomial construction.
We include the cost of the three free factorial bases and the diagonal in
the allowance for the two tags. The multiplier has its own cost estimate.
-/

@[expose] public section

namespace Consecutive.Fibre

open MvPolynomial Real IntegerProbe OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ Λ : Type} {q : σ} {B N T J j L : ℕ}
  {I : Bool → Finset (σ →₀ ℕ)} {P : Prices T J}

abbrev ProbeIndex (I : Bool → Finset (σ →₀ ℕ)) (j L : ℕ) :=
  Mon σ j × Fin L × Fin L × Decode.Row I

/-- Both alternatives at every target, including the two evaluation indices. -/
noncomputable def targetArray (K : Type*) [Field K] (q : σ) (B N T J j L n b m : ℕ)
    (D Y : MvPolynomial σ ℤ) (I : Bool → Finset (σ →₀ ℕ)) (z : Λ → σ → ℤ)
    (alt : Bool) (l : Λ) (k : ProbeIndex I j L) : K :=
  coupledProbe q B N T J j I (multiplier K q B n b m D Y)
    (fun i => (z l i : K)) alt k.2.1.val k.2.2.1.val k.2.2.2 k.1

theorem priced_bound {z : σ → ℂ} {w : σ → ℝ} {E : ℝ} {a c : ℕ}
    (hz : TranslationCost q B N z w E) (hT : 0 < T)
    (hi : ∀ b, ∀ i ∈ I b, i q < N * T)
    (ha : a < N * T) (hc : c < N * T)
    {F : MvPolynomial σ ℂ} (hF : Cost (MvPolynomial.translate z F) P.multiplier)
    (hrow : ∀ b, ∀ i ∈ I b, Finsupp.weight w i ≤ P.budget b * P.wide)
    (hTag : ((a : ℝ) + c) * w q + 3 * T * E + J * log N.lcmUpto ≤ 2 * P.tag)
    (alt : Bool) (row : Decode.Row I) (u : Mon σ j) :
    ‖coupledProbe q B N T J j I F z alt a c row u‖ ≤
      exp (IntegerProbe.cost T J P.budget P.wide P.multiplier P.tag alt) := by
  apply (hz.weighted_probe_le hT hi ha hc hF (R := fun b => P.budget b * P.wide)
    hrow le_rfl J alt row u).trans
  apply Real.exp_le_exp.mpr
  cases alt <;> simp only [IntegerProbe.cost, blockExponent, Bool.false_eq_true,
    ite_false, ite_true, Nat.cast_zero, zero_mul] <;> linarith only [hTag]

variable {z : Λ → σ → ℤ} {n b m : ℕ} {D Y : MvPolynomial σ ℤ}

theorem cast_targetArray (K : Type*) [Field K] [CharZero K] (hn : n ≤ N)
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < N * T) (hL : L ≤ N * T)
    {alt : Bool} {l : Λ} {u : ProbeIndex I j L} {r : ℤ}
    (hr : (r : ℂ) = targetArray ℂ q B N T J j L n b m D Y I z alt l u) :
    (r : K) = targetArray K q B N T J j L n b m D Y I z alt l u := by
  rw [targetArray, coupledProbe, Matrix.of_apply] at hr ⊢
  by_cases h : u.2.2.2.1 = alt
  · rw [ite_eq_left h] at hr ⊢
    exact Decode.reduce_entry (Int.castRingHom K) (f := Int.castRingHom ℂ)
      Int.cast_injective (by exact_mod_cast Nat.factorial_ne_zero N)
      (by exact_mod_cast Nat.factorial_ne_zero N) hn hT (hi _ _ u.2.2.2.2.property)
      (u.2.1.isLt.trans_le hL) (u.2.2.1.isLt.trans_le hL) (x := z l) hr
  · rw [ite_eq_right h] at hr ⊢
    exact_mod_cast hr

/-- One array of integers works in every characteristic-zero field.
The second block has a common positive divisor over all targets,
rows, Taylor orders, and both tag indices. -/
theorem saving_of_target_data {x D₀ y h : ℕ} {X₀ : Λ → ℕ} {w : σ → ℝ} {E : ℝ}
    (hz : ∀ l, z l q = X₀ l)
    (hD : ∀ l, MvPolynomial.eval (z l) D = D₀)
    (hY : ∀ l, MvPolynomial.eval (z l) Y = y)
    (hn : 0 < n) (hnN : n ≤ N) (hh : 2 * h ≤ n)
    (h₁ : ∀ l, X₀ l ≤ x + h) (h₂ : ∀ l, x ≤ X₀ l + h)
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < N * T)
    (hL : L ≤ N * T) (hj : j ≤ J)
    (hCore : 0 < commonCore x n h D₀ b y m)
    (hGain : (P.Γ - P.g) * P.M ≤ log (commonCore x n h D₀ b y m : ℝ))
    (hcost : ∀ l, TranslationCost q B N (fun i => (z l i : ℂ)) w E)
    (hF : ∀ l, Cost (MvPolynomial.translate (fun i => (z l i : ℂ))
      (multiplier ℂ q B n b m D Y)) P.multiplier)
    (hrow : ∀ t, ∀ i ∈ I t, Finsupp.weight w i ≤ P.budget t * P.wide)
    (hTag : ∀ a < L, ∀ c < L,
      ((a : ℝ) + c) * w q + 3 * T * E + J * log N.lcmUpto ≤ 2 * P.tag) :
    ∃ S : Bool → Λ → ProbeIndex I j L → ℤ,
      Saving S P (Prices.divisor (commonCore x n h D₀ b y m) T J J) ∧
      ∀ (K : Type*) [Field K] [CharZero K] (alt : Bool) (l : Λ) (k : ProbeIndex I j L),
        (S alt l k : K) = targetArray K q B N T J j L n b m D Y I z alt l k := by
  have hentry (alt : Bool) (l : Λ) (k : ProbeIndex I j L) :
      ∃ r : ℤ, (commonCore x n h D₀ b y m : ℤ) ^ (if alt then T - 3 * J else 0) ∣ r ∧
        (r : ℂ) = targetArray ℂ q B N T J j L n b m D Y I z alt l k :=
    target_coupledProbe ℂ (hz l) (hD l) (hY l) hn hnN hh (h₁ l) (h₂ l) hT hi
      (k.2.1.isLt.trans_le hL) (k.2.2.1.isLt.trans_le hL) hj B b m alt k.2.2.2 k.1
  choose S hdiv hcast using hentry
  have hbound (alt : Bool) (l : Λ) (k : ProbeIndex I j L) :
      |(S alt l k : ℝ)| ≤ exp (IntegerProbe.cost T J P.budget P.wide P.multiplier P.tag alt) := by
    rw [← Complex.norm_intCast, hcast]
    exact priced_bound (hcost l) hT hi (k.2.1.isLt.trans_le hL) (k.2.2.1.isLt.trans_le hL)
      (hF l) hrow (hTag _ k.2.1.isLt _ k.2.2.1.isLt) alt k.2.2.2 k.1
  refine ⟨S, ⟨Prices.divisor_positive (by exact_mod_cast hCore) T J J,
    P.gain le_rfl ?_, ?_, ?_, ?_⟩, ?_⟩
  · rwa [Int.cast_natCast, Real.log_abs]
  · exact fun l k => (hbound false l k).trans (Real.exp_le_exp.mpr P.first_cost)
  · intro l k
    rw [Prices.divisor, show 2 * J + J = 3 * J by omega]
    exact hdiv true l k
  · exact fun alt l k => (hbound alt l k).trans (Real.exp_le_exp.mpr (P.upper alt))
  · intro K inst char alt l k
    exact cast_targetArray K hnN hT hi hL (hcast alt l k)

end Consecutive.Fibre
