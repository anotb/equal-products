module

public import Runs.DetectFinite
public import Runs.FibreForms

/-!
# The detector factor is the ordinary multiplier

The fields used for the ordinary and auxiliary arguments need not have
the same characteristic. A single integer polynomial represents n! times
the multiplier in every field in which n! is nonzero.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial Consecutive.WittGrid Consecutive.Realize Consecutive.Elim Five Six

variable {L J : ℕ}

theorem scaledN_eq_binomial (K : Type) [Field K] (B n : ℕ) :
    scaledN K B n = Fibre.binomialPoly K B n := by
  by_cases hn : n = 0
  · simp [hn,Fibre.binomialPoly,Fibre.basisFactor]
  · simp [scaledN,Fibre.binomialPoly,Fibre.basisFactor,normalScale,hn]

/-- Identify the output factor in the notation of the ordinary probes. -/
theorem fixedFactor_mul (K : Type) [Field K] (len : Entry L J → ℕ) (B n z b : ℕ) :
    fixedFactor K (Q len) B n z b =
      Fibre.multiplier K (.x : Slot len) B n b z (digitPoly len .D) (digitPoly len .Y) := by
  rw [fixedFactor, divPower, leadingTerm, xySub, map_mul, map_pow, atX,
    ← Polynomial.aeval_algHom_apply, aeval_X, aeval_X, scaledT, scaledN_eq_binomial,
    Polynomial.taylor_apply, Fibre.multiplier, Fibre.shiftedFactor, Fibre.liftUniv,
    Int.cast_one, Polynomial.C_1]
  have hx : liftPoly K (xy (Q len) false) = X Slot.x := by
    change MvPolynomial.map (Int.castRingHom K) (X Slot.x : MvPolynomial (Slot len) ℤ) = _
    exact map_X ..
  rw [hx]
  rfl

/-- Integer polynomial clearing the n! denominator of m₀. -/
def clearedFactor (len : Entry L J → ℕ) (B n z b : ℕ) : MvPolynomial (Slot len) ℤ :=
  digitPoly len .D ^ b *
    (C (Fibre.basisFactor B n : ℤ) *
      Polynomial.aeval (X Slot.x + 1) (ascPochhammer ℤ n) * digitPoly len .Y ^ z)

theorem lift_asc (K : Type) [Field K] {σ : Type} (x : MvPolynomial σ ℤ) (n : ℕ) :
    liftPoly K (Polynomial.aeval x (ascPochhammer ℤ n)) =
      Polynomial.aeval (liftPoly K x) (ascPochhammer K n) := by
  induction n with
  | zero => simp [liftPoly]
  | succ n ih =>
    simp only [liftPoly, ascPochhammer_succ_right, map_mul, map_add, map_natCast,
      Polynomial.aeval_X] at *
    rw [ih]

theorem lift_clearedFactor (K : Type) [Field K] (len : Entry L J → ℕ) (B n z b : ℕ)
    (hn : (n.factorial:K) ≠ 0) :
    liftPoly K (clearedFactor len B n z b) =
      C (n.factorial : K) * fixedFactor K (Q len) B n z b := by
  have hx := lift_asc K (X Slot.x + 1 : MvPolynomial (Slot len) ℤ) n
  rw [fixedFactor_mul, Fibre.multiplier, Fibre.shiftedFactor, Fibre.liftUniv, Fibre.binomialPoly,
    Polynomial.aeval_comp, map_add, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
    Int.cast_one, map_one, map_mul, Polynomial.aeval_C, algebraMap_eq]
  simp only [liftPoly,clearedFactor,map_mul,map_pow, map_add, map_X, map_one, map_natCast] at hx ⊢
  rw [hx]
  have he : C (n.factorial : K) *
      (C ((Fibre.basisFactor B n : K) / n.factorial) : MvPolynomial (Slot len) K) =
      C (Fibre.basisFactor B n : K) := by rw [← map_mul, mul_div_cancel₀ _ hn]
  simp only [map_natCast] at he
  rw [← he]
  ring

end Consecutive.Detect
