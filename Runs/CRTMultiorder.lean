module

public import Runs.CRTTaylor
public import Runs.CRTProbeCoordinates

/-!
# Simultaneous higher-precision simulation of coupled probes

The column shift uses the helper orders through J. Only the lower
orders of the target are requested. When target and helper spaces
must have the same dimension we pad the target columns with zeros.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open Label
variable {σ R V Λ U : Type} [CommRing R] [Fintype σ] {j J b : ℕ}
variable {x y : Λ → σ → R} {ℓ : R}

/-- The same coefficient shift works for all tags and rows. -/
theorem jetProbe_shift_dvd (hxy : ∀ l i, ℓ ∣ x l i - y l i) (ht : j+b ≤ J+1)
    (w : V → MvPolynomial σ R) (r : Λ → U → MvPolynomial σ R)
    (l : Λ) (m : Mon σ j) (v v' : V) (i : U) :
    ℓ^b ∣ jetProbe j x w r l m v v' i -
      ∑ a : Mon σ J, jetProbe J y w r l a v v' i * columnShift J j (x l) (y l) a m :=
  shift_dvd (hxy l) ht _ m

theorem jetProbe_diff_shift_dvd (hxy : ∀ l i, ℓ ∣ x l i - y l i) (ht : j+b ≤ J+1)
    (w : V → MvPolynomial σ R) (r q : Λ → U → MvPolynomial σ R)
    (l : Λ) (m : Mon σ j) (v v' : V) (i : U) :
    ℓ^b ∣ (jetProbe j x w r l m v v' i - jetProbe j x w q l m v v' i) -
      ∑ a : Mon σ J, (jetProbe J y w r l a v v' i - jetProbe J y w q l a v v' i) *
        columnShift J j (x l) (y l) a m := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm]
  exact dvd_sub (jetProbe_shift_dvd hxy ht w r l m v v' i)
    (jetProbe_shift_dvd hxy ht w q l m v v' i)

/-- Zero-padding from the target order to the helper order. -/
def pad (J : ℕ) (P : Probe Λ (Mon σ j) V U R) : Probe Λ (Mon σ J) V U R :=
  fun l m v v' i =>
    if h : m.val.degree ≤ j then P l ⟨m.val,h⟩ v v' i else 0

def paddedShift (J j : ℕ) (x y : σ → R) : Matrix (Mon σ J) (Mon σ J) R :=
  Matrix.of fun a m =>
    if h : m.val.degree ≤ j then columnShift J j x y a ⟨m.val,h⟩ else 0

theorem pad_shift_dvd (hxy : ∀ l i, ℓ ∣ x l i - y l i) (ht : j+b ≤ J+1)
    (w : V → MvPolynomial σ R) (r q : Λ → U → MvPolynomial σ R)
    (l : Λ) (m : Mon σ J) (v v' : V) (i : U) :
    ℓ^b ∣ (pad J (jetProbe j x w r) l m v v' i - pad J (jetProbe j x w q) l m v v' i) -
      ∑ a : Mon σ J, (jetProbe J y w r l a v v' i - jetProbe J y w q l a v v' i) *
        paddedShift J j (x l) (y l) a m := by
  by_cases h : m.val.degree ≤ j
  · simpa only [pad, paddedShift, Matrix.of_apply, dite_true, h] using
      jetProbe_diff_shift_dvd hxy ht w r q l ⟨m.val,h⟩ v v' i
  · simp [pad, paddedShift, h]

section Integer
variable {x y : Λ → σ → ℤ} {ℓ : ℕ}
variable {I : Bool → Finset (σ →₀ ℕ)}

theorem coupled_shift_congr (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ]) (ht : j+b ≤ J+1)
    (f : MvPolynomial σ ℤ) (T J₀ : ℕ) (w : V → MvPolynomial σ ℤ)
    (l : Λ) (m : Mon σ j) (v v' : V) (i : Row I) :
    (coupled I f T J₀ j x w false l m v v' i - coupled I f T J₀ j x w true l m v v' i) ≡
      (∑ a : Mon σ J, (coupled I f T J₀ J y w false l a v v' i -
        coupled I f T J₀ J y w true l a v v' i) * columnShift J j (x l) (y l) a m)
          [ZMOD ((ℓ:ℤ)^b)] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact jetProbe_diff_shift_dvd
    (fun l i => Int.modEq_iff_dvd.mp (hxy l i).symm) ht w
    (fun _ => row I f T J₀ false) (fun _ => row I f T J₀ true) l m v v' i

theorem probe_shift_congr (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ]) (ht : j+b ≤ J+1)
    (f : MvPolynomial σ ℤ) (T J₀ : ℕ) (l : Λ) (m : Mon σ j) (i : Row I) :
    (probe j I (factor f T J₀) (x l) false i m - probe j I (factor f T J₀) (x l) true i m) ≡
      (∑ a : Mon σ J, (probe J I (factor f T J₀) (y l) false i a -
        probe J I (factor f T J₀) (y l) true i a) * columnShift J j (x l) (y l) a m)
          [ZMOD ((ℓ:ℤ)^b)] := by
  simpa only [ordinary] using coupled_shift_congr hxy ht f T J₀
    (fun _ : Unit => 1) l m () () i

end Integer

end Consecutive.IntegerProbe
