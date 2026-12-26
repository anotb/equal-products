module

public import Runs.DecodeRing

/-!
# Reduction of integral binomial probes

The partial denominators in the formula are inverted before changing
characteristic. Every integral lift of the original entry therefore
reduces to exactly the same coefficient in the residue field.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open Consecutive.Fibre MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction

variable {σ R K L : Type*} [CommRing R] [Field K] [Field L]
    {T B N a c i n b m J j : ℕ}

abbrev Localized (R : Type*) [CommRing R] (N : ℕ) := Localization.Away (N.factorial : R)

theorem lift_injective {f : R →+* K} {u : R}
    (hf : Function.Injective f) (hu : IsUnit (f u)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away u) u hu) := by
  unfold IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  constructor
  · intro he
    simpa only [IsLocalization.Away.lift_eq] using
      congrArg (IsLocalization.Away.lift (S := Localization.Away u) u hu) he
  · exact fun he => congrArg _ (hf he)

theorem natural_unit {f : R →+* K} (hN : (N.factorial : K) ≠ 0) :
    IsUnit (f (N.factorial : R)) := by
  rw [map_natCast]
  exact isUnit_iff_ne_zero.mpr hN

theorem lift_entry {f : R →+* K} (hN : (N.factorial : K) ≠ 0) (hn : n ≤ N)
    (hT : 0 < T) {q : σ} {i : σ →₀ ℕ}
    (hi : i q < N*T) (ha : a < N*T) (hc : c < N*T)
    (B J b m : ℕ) (D Y : MvPolynomial σ ℤ) (x : σ → R) (u : σ →₀ ℕ) (e : ℕ) :
    IsLocalization.Away.lift (S := Localized R N) (N.factorial : R)
      (natural_unit (f := f) hN)
      (Local.entry q B N T J (algebraMap R (Localized R N) ∘ x) u
        (Local.factor _ q B n b m D Y ^ e) i a c) =
    probeEntry q B N T J (f ∘ x) u (Fibre.multiplier K q B n b m D Y ^ e) i a c := by
  have hu : IsUnit (N.factorial : Localized R N) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit
      (S := Localized R N) (N.factorial : R)
  rw [Local.map_entry _ hu hn hT hi ha hc]
  have hx : IsLocalization.Away.lift (S := Localized R N) (N.factorial : R)
      (natural_unit (f := f) hN) ∘ (algebraMap R (Localized R N) ∘ x) = f ∘ x := by
    funext i
    exact IsLocalization.Away.lift_eq _ _ (x i)
  rw [hx]

theorem reduce_entry {f : R →+* K} (g : R →+* L) (hf : Function.Injective f)
    (hN : (N.factorial : K) ≠ 0) (hN' : (N.factorial : L) ≠ 0) (hn : n ≤ N)
    (hT : 0 < T) {q : σ} {i : σ →₀ ℕ}
    (hi : i q < N*T) (ha : a < N*T) (hc : c < N*T)
    {D Y : MvPolynomial σ ℤ} {x : σ → R} {u : σ →₀ ℕ} {e : ℕ} {r : R}
    (hr : f r = probeEntry q B N T J (f ∘ x) u
      (Fibre.multiplier K q B n b m D Y ^ e) i a c) :
    g r = probeEntry q B N T J (g ∘ x) u
      (Fibre.multiplier L q B n b m D Y ^ e) i a c := by
  rw [← lift_entry (f := f) hN hn hT hi ha hc] at hr
  rw [← lift_entry (f := g) hN' hn hT hi ha hc]
  have h := lift_injective hf (natural_unit hN) ((IsLocalization.Away.lift_eq
    (S := Localized R N) _ (natural_unit (f := f) hN) r).trans hr)
  rw [← h, IsLocalization.Away.lift_eq]

theorem reduce_coupled {f : R →+* K} (g : R →+* L) (hf : Function.Injective f)
    (hN : (N.factorial : K) ≠ 0) (hN' : (N.factorial : L) ≠ 0) (hn : n ≤ N)
    (hT : 0 < T) {q : σ} {I : Bool → Finset (σ →₀ ℕ)}
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T) (ha : a < N*T) (hc : c < N*T)
    {D Y : MvPolynomial σ ℤ} {x : σ → R} {t : Bool} {r : Matrix (Row I) (Mon σ j) R}
    (hr : r.map f = coupledProbe q B N T J j I (Fibre.multiplier K q B n b m D Y)
      (f ∘ x) t a c) :
    r.map g = coupledProbe q B N T J j I (Fibre.multiplier L q B n b m D Y)
      (g ∘ x) t a c := by
  ext i u
  have he := congrArg (fun M => M i u) hr
  simp only [Matrix.map_apply,coupledProbe,Matrix.of_apply] at he ⊢
  split
  · exact reduce_entry g hf hN hN' hn hT (hi _ _ i.2.property) ha hc
      (x := x) ((he.trans (ite_eq_left ‹_›)))
  · rw [ite_eq_right ‹_›] at he
    rw [hf (he.trans (map_zero f).symm), map_zero]

theorem coupled_zero (q : σ) (B N T J j : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (P : MvPolynomial σ K) (x : σ → K) (t : Bool) :
    coupledProbe q B N T J j I P x t 0 0 =
    binomialProbe q B N T J j I (Decode.multiplier P T J) x t := by
  have he : (fun t => P ^ blockExponent T J t) = Decode.multiplier P T J := by
    funext t
    cases t <;> simp [blockExponent,Decode.multiplier]
  rw [coupledProbe_zero, he]

theorem reduce_binomial {f : R →+* K} (g : R →+* L) (hf : Function.Injective f)
    (hN : (N.factorial : K) ≠ 0) (hN' : (N.factorial : L) ≠ 0) (hn : n ≤ N)
    (hT : 0 < T) (hpos : 0 < N) {q : σ} {I : Bool → Finset (σ →₀ ℕ)}
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T)
    {D Y : MvPolynomial σ ℤ} {x : σ → R} {t : Bool} {r : Matrix (Row I) (Mon σ j) R}
    (hr : r.map f = binomialProbe q B N T J j I
      (Decode.multiplier (Fibre.multiplier K q B n b m D Y) T J) (f ∘ x) t) :
    r.map g = binomialProbe q B N T J j I
      (Decode.multiplier (Fibre.multiplier L q B n b m D Y) T J) (g ∘ x) t := by
  rw [← coupled_zero] at hr ⊢
  have hp : 0 < N*T := Nat.mul_pos hpos hT
  exact reduce_coupled g hf hN hN' hn hT hi hp hp (x := x) hr

end Consecutive.Decode
