module

public import Runs.CRTLocal

/-!
# Binomial probes in the local ring

Unlike the characteristic-zero formula, the expression used for
Taylor translation stays in the valuation ring. We use a single
factor L^J on the joint product, including both evaluation tags.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
namespace Binomial
variable {σ K R : Type} [Field K] [CommRing R]
variable {T J j b B n m N L d ℓ : ℕ} {q : σ} {I : Bool → Finset (σ →₀ ℕ)}
variable {D Y : MvPolynomial σ ℤ}

def polynomial (R : Type) [CommRing R] (q : σ) (B N T J n b m : ℕ)
    (D Y : MvPolynomial σ ℤ) (a : Bool) (u v : ℕ) (r : Row I) : MvPolynomial σ R :=
  if r.1 = a then
    C ((N.lcmUpto : R)^J) *
      (Decode.Local.factor R q B n b m D Y ^ Fibre.blockExponent T J a *
        Decode.Local.products R q B T r.2.val u v)
  else 0

theorem map_probe (φ : R →+* K) (hN : IsUnit (N.factorial : R))
    (hn : n ≤ N) (hT : 0 < T)
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T)
    (hu : L ≤ N*T) (x : σ → R) (o : Mon σ j) (a : Bool) (u v : Fin L) (r : Row I) :
    φ (coeff o.val (translate x (polynomial R q B N T J n b m D Y a u.val v.val r))) =
      Fibre.coupledProbe q B N T J j I
        (Fibre.multiplier K q B n b m D Y) (φ ∘ x) a u.val v.val r o := by
  rw [polynomial, Fibre.coupledProbe, Matrix.of_apply]
  by_cases hr : r.1 = a
  · rw [ite_eq_left hr, ite_eq_left hr, map_mul, translate_C, coeff_C_mul_apply]
    exact Decode.Local.map_entry φ hN hn hT (hi _ _ r.2.property)
      (u.isLt.trans_le hu) (v.isLt.trans_le hu) B J b m D Y x o.val _
  · simp [hr]

/-- Entry in the coefficient field for either orientation of a row. -/
def entry (K : Type) [Field K] (q : σ) (B N T J n b m : ℕ)
    (D Y : MvPolynomial σ ℤ) (x : σ → K)
    (a : Bool) (u v : Fin L) (r : Row I) (o : Mon σ J) : K :=
  Fibre.coupledProbe q B N T J J I
    (Fibre.multiplier K q B n b m D Y) x a u.val v.val r o

/-- Higher helper orders supply lower target columns through the
specified prime power, with zeros on padded columns. -/
theorem local_shift_dvd [Fintype σ] {x y : σ → R} {p : R}
    (hx : ∀ i, p ∣ x i - y i) (ht : j + d ≤ J + 1) (F : MvPolynomial σ R)
    (o : Mon σ J) :
    p^d ∣ (if j < o.val.degree then 0 else coeff o.val (translate x F)) -
      ∑ k : Mon σ J, coeff k.val (translate y F) * paddedShift J j x y k o := by
  by_cases ho : o.val.degree ≤ j
  · simp only [paddedShift, Matrix.of_apply, dite_eq_left ho, ite_eq_right (not_lt.mpr ho)]
    exact shift_dvd hx ht _ ⟨o.val,ho⟩
  · simp [paddedShift, ho, lt_of_not_ge ho]

def change [NumberField K] (w : FinPlace K) (j J : ℕ) (x y : σ → 𝓞 K)
    (m k : Mon σ J) : K :=
  Local.includeRing w (paddedShift J j (Local.toLocal w ∘ x) (Local.toLocal w ∘ y) k m)

theorem one_column [Fintype σ] [NumberField K]
    (w : PPlace K ℓ) (hℓ : N < ℓ)
    {x y : σ → 𝓞 K}
    (hx : ∀ i, w.val.abv ((x i:K)-y i) ≤ w.val.abv (ℓ:K))
    (ht : j + d ≤ J+1) (hn : n ≤ N) (hT : 0 < T)
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T) (hu : L ≤ N*T)
    (o : Mon σ J) (a : Bool) (u v : Fin L) (r : Row I) :
    w.val.abv ((if j < o.val.degree then 0 else
        entry K q B N T J n b m D Y (Readout.coefficient ∘ x) a u v r o) -
      ∑ k : Mon σ J, entry K q B N T J n b m D Y (Readout.coefficient ∘ y) a u v r k *
        change w.val j J x y o k) ≤ w.val.abv ((ℓ:K)^d) := by
  let R := Local.integers w.val
  let φ := Local.includeRing w.val
  let X' := Local.toLocal w.val ∘ x
  let Y' := Local.toLocal w.val ∘ y
  let A := polynomial R q B N T J n b m D Y a u.val v.val r
  have hd : ∀ i, (ℓ:R) ∣ X' i - Y' i := fun i => Local.sub_dvd w.val (hx i)
  have hh := Local.transport w.val (local_shift_dvd hd ht A o)
  have hmap (z : σ → 𝓞 K) (k : Mon σ J) :
      φ (coeff k.val (translate (Local.toLocal w.val ∘ z) A)) =
        entry K q B N T J n b m D Y (Readout.coefficient ∘ z) a u v r k :=
    map_probe φ (Local.factorial_unit w hℓ) hn hT hi hu _ k a u v r
  change w.val.abv (φ (_ - ∑ k : Mon σ J, coeff k.val (translate Y' A) *
    paddedShift J j X' Y' k o)) ≤ _ at hh
  simp only [map_sub, map_sum, map_mul, apply_ite φ, map_zero] at hh
  unfold X' Y' at hh
  simp only [hmap] at hh
  exact hh

end Binomial

end Consecutive.IntegerProbe
