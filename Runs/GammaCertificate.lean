module

public import Runs.GammaDenom
public import OAI.NumberTheory.ABC.Witt.Vec
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Arbitrarily large certificate primes by Schur and ordinary Hensel lifting.
The construction gives a single degree-one embedding for the whole field. -/

@[expose] public section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Filter OAI.NumberTheory.ABC.Witt

/-- Each sufficiently large prime divisor of a value yields a lift to ℤ_p. -/
theorem simple_of_bezout {F A B : ℤ[X]} {D x : ℤ}
    (hD : D ≠ 0) (he : A * F + B * F.derivative = C D)
    {p : ℕ} [Fact p.Prime] (hp : D.natAbs < p) (hx : (p : ℤ) ∣ F.eval x) :
    ∃ z : ℤ_[p], (F.map (Int.castRingHom ℤ_[p])).eval z = 0 := by
  have hz : ‖aeval (x : ℤ_[p]) F‖ < 1 := by
    rw [← eval_map_algebraMap, algebraMap_int_eq, PadicInt.norm_lt_one_iff_dvd]
    change (p : ℤ_[p]) ∣ eval (Int.castRingHom _ x) _
    rw [eval_map_apply]
    simpa only [map_natCast] using map_dvd (Int.castRingHom ℤ_[p]) hx
  have hd : IsUnit (aeval (x : ℤ_[p]) F.derivative) := by
    by_contra h
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← eval_map_algebraMap, algebraMap_int_eq] at h
    change PadicInt.toZMod (eval (Int.castRingHom _ x) _) = 0 at h
    rw [eval_map_apply, Int.coe_castRingHom, map_intCast] at h
    have hx' : ((F.eval x : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
    have h0 := congrArg (fun Q : ℤ[X] => ((Q.eval x : ℤ) : ZMod p)) he
    simp only [eval_add, eval_mul, eval_C, Int.cast_add, Int.cast_mul, hx', h,
      mul_zero, add_zero] at h0
    have hdiv : p ∣ D.natAbs := Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0.symm))
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hdiv)
  have h : ‖aeval (x : ℤ_[p]) F‖ < ‖aeval (x : ℤ_[p]) F.derivative‖ ^ 2 := by
    rw [PadicInt.isUnit_iff.mp hd, one_pow]
    exact hz
  obtain ⟨z, hz', _⟩ := hensels_lemma h
  rw [← eval_map_algebraMap, algebraMap_int_eq] at hz'
  exact ⟨z, hz'⟩

/-- An arbitrary number field embeds into ℚ_p for arbitrarily large p. -/
theorem frequently_padic (K : Type) [Field K] [NumberField K] :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (K →+* ℚ_[p]) := by
  obtain ⟨F, hF, ⟨D, hD, A, B, he⟩, root⟩ := primitive_integral_equation K
  apply frequently_atTop.mpr
  intro N
  obtain ⟨p, hp, hp', x, hx⟩ := schur F hF (max N D.natAbs)
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨z, hz⟩ := simple_of_bezout hD he (lt_of_le_of_lt (le_max_right ..) hp) hx
  refine ⟨p, (le_max_left _ _).trans hp.le, inferInstance, root ℚ_[p] (z : ℚ_[p]) ?_⟩
  have h := congrArg (algebraMap ℤ_[p] ℚ_[p]) hz
  rw [← eval_map_apply, Polynomial.map_map, map_zero] at h
  rw [Subsingleton.elim ((algebraMap ℤ_[p] ℚ_[p]).comp (Int.castRingHom _))
    (Int.castRingHom ℚ_[p])] at h
  exact h

/-- An integral element lands in ℤ_p under any embedding into ℚ_p. -/
def padicRestriction {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (f : K →+* ℚ_[p]) : 𝓞 K →+* ℤ_[p] :=
  (f.comp (algebraMap (𝓞 K) K)).codRestrict (PadicInt.subring p) (by
    intro x
    have hi : IsIntegral ℤ (f (x : K)) := IsIntegral.map f.toIntAlgHom x.isIntegral_coe
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_top (A := ℤ_[p]))
    change f (x : K) ∈ PadicInt.subring p
    rw [← hu]
    exact u.property)

/-- The integral reduction attached to the selected degree-one embedding. -/
def wittReduction {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (s : ℕ) (i : K →+* ℚ_[p]) : 𝓞 K →+* W p s (ZMod p) :=
  W.ofFull.comp ((WittVector.fromPadicInt p).comp (padicRestriction i))

theorem frequently_witt (K : Type) [Field K] [NumberField K] (s : ℕ) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (𝓞 K →+* W p s (ZMod p)) := by
  refine (frequently_padic K).mono ?_
  rintro p ⟨hp, ⟨i⟩⟩
  exact ⟨hp, ⟨wittReduction s i⟩⟩

/-- Any property proved eventually for every reduction holds for one common
reduction at arbitrarily large primes. -/
theorem certificate_primes {K : Type} [Field K] [NumberField K] {s : ℕ}
    {P : ∀ p : ℕ, [Fact p.Prime] → (𝓞 K →+* W p s (ZMod p)) → Prop}
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), P p φ) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (φ : 𝓞 K →+* W p s (ZMod p)), P p φ := by
  refine ((frequently_witt K s).and_eventually h).mono ?_
  rintro p ⟨⟨hp, ⟨φ⟩⟩, hφ⟩
  exact ⟨hp, φ, hφ φ⟩

end Consecutive.Gamma
