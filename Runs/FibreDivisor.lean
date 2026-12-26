module

public import Runs.FibreTranslate
public import Runs.DetectFixedHeight

/-!
# Divisibility in the coupled target probes

The integer common to all target points is the normalized core times
the fixed-value powers of D and Y. A Taylor order costs at most one
copy per unit of total order, after the common diagonal clearing.
-/

@[expose] public section

namespace Consecutive.Fibre

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ K : Type*} [Field K]

theorem eval_liftUniv (z : σ → K) (q : σ) (p : Polynomial K) :
    MvPolynomial.eval z (liftUniv q p) = p.eval (z q) := by
  rw [liftUniv, Polynomial.aeval_def, MvPolynomial.algebraMap_eq,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, Polynomial.eval_eq_sum,
    Polynomial.sum_def]
  simp only [map_mul, eval_C, map_pow, eval_X]

variable [CharZero K]

theorem eval_shiftedFactor (z : σ → K) (q : σ) (B n : ℕ) (v : ℤ) :
    MvPolynomial.eval z (shiftedFactor K q B n v) =
      (basisFactor B n : K) * Ring.multichoose (z q + v) n := by
  rw [shiftedFactor, eval_liftUniv, binomialPoly_comp, ← Polynomial.coe_evalRingHom,
    map_mul, map_natCast, Ring.map_multichoose, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

theorem eval_integerPoly (K : Type*) [Field K] (z : σ → ℤ) (D : MvPolynomial σ ℤ) :
    MvPolynomial.eval (fun i => (z i : K)) (MvPolynomial.map (Int.castRingHom K) D) =
      (MvPolynomial.eval z D : K) :=
  (MvPolynomial.map_eval (Int.castRingHom K) z D).symm

/-- The exact common divisor `d t_core` of the multipliers. -/
def commonCore (x n h D b y m : ℕ) : ℕ :=
  D ^ b * (Detect.binomCore x n h * y ^ m)

variable {q : σ} {z : σ → ℤ} {D Y : MvPolynomial σ ℤ}
  {X₀ D₀ y x n h N T J B : ℕ}

theorem eval_multiplier_target (K : Type*) [Field K] [CharZero K]
    (hz : z q = X₀) (hD : MvPolynomial.eval z D = D₀) (hY : MvPolynomial.eval z Y = y)
    (hn : 0 < n) (B b m : ℕ) :
    MvPolynomial.eval (fun i => (z i : K)) (multiplier K q B n b m D Y) =
      ((D₀ ^ b * (B * Detect.binom X₀ n * y ^ m) : ℕ) : K) := by
  rw [multiplier, map_mul, map_pow, eval_integerPoly, map_mul, eval_shiftedFactor,
    map_pow, eval_integerPoly, hz, hD, hY, basisFactor, ite_eq_right hn.ne',
    Int.cast_one, Int.cast_natCast X₀, ← Detect.binom_eq_multichoose K X₀ n]
  simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]

/-- The scaling by `L^J` leaves the common divisor in the second
block, with no condition on which factors contributed to the order. -/
theorem target_probeEntry (K : Type*) [Field K] [CharZero K]
    (hz : z q = X₀) (hD : MvPolynomial.eval z D = D₀) (hY : MvPolynomial.eval z Y = y)
    (hn : 0 < n) (hnN : n ≤ N) (hh : 2 * h ≤ n) (h₁ : X₀ ≤ x + h) (h₂ : x ≤ X₀ + h)
    {i u : σ →₀ ℕ} {a c : ℕ} (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T)
    (hc : c < N * T) (hu : u.degree ≤ J) (B b m : ℕ) (alt : Bool) :
    ∃ r : ℤ, (commonCore x n h D₀ b y m : ℤ) ^ (if alt then T - 3 * J else 0) ∣ r ∧
      (r : K) = probeEntry q B N T J (fun j => (z j : K)) u
        (multiplier K q B n b m D Y ^ blockExponent T J alt) i a c := by
  have hlabel := integer_jetLabel K q B N z
  have hP := hlabel.multiplier_mem hnN b m D Y
  cases alt with
  | false =>
    have hp : MvPolynomial.translate (fun j => (z j : K))
        (multiplier K q B n b m D Y ^ blockExponent T J false) ∈
        integralJets σ (Int.castRingHom K) N.lcmUpto := by
      rw [map_pow]
      exact Subring.pow_mem _ hP _
    obtain ⟨r, hr⟩ := hlabel.probeEntry_mem hT hi ha hc hu hp
    exact ⟨r, by simp, hr⟩
  | true =>
    let t := D₀ ^ b * (B * Detect.binom X₀ n * y ^ m)
    have hd : (commonCore x n h D₀ b y m : ℤ) ∣ (t : ℤ) :=
      Nat.cast_dvd_cast (Detect.binomCore_target hh h₁ h₂ (D₀ ^ b) y m B)
    have he : Int.castRingHom K (t : ℤ) =
        MvPolynomial.eval (fun j => (z j : K)) (multiplier K q B n b m D Y) := by
      change ((t : ℤ) : K) = _
      rw [Int.cast_natCast, eval_multiplier_target K hz hD hY hn]
    exact hlabel.probeEntry_dvd Int.cast_injective hT hi ha hc hu hP he hd

/-- Entrywise target theorem with the row and column types of the decoder. -/
theorem target_coupledProbe (K : Type*) [Field K] [CharZero K]
    (hz : z q = X₀) (hD : MvPolynomial.eval z D = D₀) (hY : MvPolynomial.eval z Y = y)
    (hn : 0 < n) (hnN : n ≤ N) (hh : 2 * h ≤ n) (h₁ : X₀ ≤ x + h) (h₂ : x ≤ X₀ + h)
    {I : Bool → Finset (σ →₀ ℕ)} {a c j : ℕ}
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < N * T) (ha : a < N * T)
    (hc : c < N * T) (hj : j ≤ J) (B b m : ℕ) (alt : Bool)
    (row : Decode.Row I) (u : Mon σ j) :
    ∃ r : ℤ, (commonCore x n h D₀ b y m : ℤ) ^ (if alt then T - 3 * J else 0) ∣ r ∧
      (r : K) = coupledProbe q B N T J j I (multiplier K q B n b m D Y)
        (fun i => (z i : K)) alt a c row u := by
  rw [coupledProbe, Matrix.of_apply]
  by_cases he : row.1 = alt
  · rw [ite_eq_left he]
    exact target_probeEntry K hz hD hY hn hnN hh h₁ h₂ hT
      (hi _ _ row.2.property) ha hc (u.le.trans hj) B b m alt
  · rw [ite_eq_right he]
    exact ⟨0, dvd_zero _, Int.cast_zero⟩

/-- The full helper matrix is integral in the monogenic order at its
algebraic point. This includes all orders through `J`, before taking
the difference of the two blocks. -/
theorem helper_coupledProbe_mem {α : K} {d : ℕ} {r : ℤ} {Z : σ → K}
    (hd : 0 < d) (hroot : (ascPochhammer K d).eval (α + 1) =
      (d.factorial : K) * (r : K))
    (v : ℤ) (hzq : Z q = α + v) (hZ : ∀ i, Z i ∈ Algebra.adjoin ℤ ({α} : Set K))
    (hnN : n ≤ N) {I : Bool → Finset (σ →₀ ℕ)} {a c j : ℕ}
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < N * T)
    (ha : a < N * T) (hc : c < N * T) (hj : j ≤ J)
    (b m : ℕ) (D Y : MvPolynomial σ ℤ) (alt : Bool)
    (row : Decode.Row I) (u : Mon σ j) :
    coupledProbe q (clearing d N) N T J j I
      (multiplier K q (clearing d N) n b m D Y) Z alt a c row u ∈
      Algebra.adjoin ℤ ({α} : Set K) := by
  have hlabel := fibre_jetLabel hd hroot v hzq hZ N
  have hP := hlabel.multiplier_mem hnN b m D Y
  rw [coupledProbe, Matrix.of_apply]
  by_cases he : row.1 = alt
  · rw [ite_eq_left he]
    have hp := Subring.pow_mem _ hP (blockExponent T J alt)
    rw [← map_pow] at hp
    have hh := hlabel.probeEntry_mem hT (hi _ _ row.2.property) ha hc (u.le.trans hj) hp
    rw [Subring.range_subtype] at hh
    exact hh
  · rw [ite_eq_right he]
    exact zero_mem _

end Consecutive.Fibre
