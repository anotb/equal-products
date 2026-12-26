module

public import Runs.FlatFibre
public import Runs.FlatHensel
public import Runs.FibreSeparate

@[expose] public section

/-!
# One simulation prime and its lifted fibre

The separable representative, the Hensel lift and the normalized projective
scale are all fixed before any coordinate polynomial is chosen.
-/

noncomputable section

open Polynomial
open Consecutive.Fibre

namespace Consecutive.Flat

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}

/-- The fibre and projective data for a single prime. -/
structure Place (ℓ d s : ℕ) [Fact ℓ.Prime] (x a r t : ℤ) (z : ℤ_[ℓ]) : Prop where
  degree_pos : 0 < d
  degree_lt : d < ℓ
  parameter : 1 ≤ a ∧ a ≤ d * (ℓ : ℤ) ^ (2 * s)
  residue : (a : ZMod (ℓ ^ (2 * s))) = ↑(Ring.multichoose (x + 1) d)
  separable : (fibrePolynomial ℚ d a).Separable
  root : atRoot (fibrePolynomial ℤ d a) z = 0
  simple : IsUnit (atRoot (fibrePolynomial ℤ d a).derivative z)
  reduction : PadicInt.toZModPow (2 * s) z = x
  normalized : Normalized (fibrePolynomial ℤ d a) ℓ s (x : ZMod (ℓ ^ (2 * s))) r t

/-- Choose a separable representative and its simple ℓ-adic root, with all
the data needed for projective normalization. -/
theorem exists_place (hd : 0 < d) (hD : d < ℓ) (hs : 0 < s) (hl : s < ℓ)
    (hder : ¬ (ℓ : ℤ) ∣ (rising (1 : ℤ) d).derivative.eval x) :
    ∃ (a r t : ℤ) (z : ℤ_[ℓ]), Place ℓ d s x a r t z := by
  have hp : 0 < (ℓ : ℤ) := by exact_mod_cast hℓ.out.pos
  obtain ⟨a, ha, ha', hres, hsep⟩ :=
    exists_separable_residue hd (pow_pos hp (2 * s)) (Ring.multichoose (x + 1) d)
  have ha'' : (a : ZMod (ℓ ^ (2 * s))) = ↑(Ring.multichoose (x + 1) d) := by
    rw [ZMod.intCast_eq_intCast_iff, Nat.cast_pow]
    exact hres
  have hn : 0 < 2 * s := by omega
  obtain ⟨hF, hF'⟩ := fibre_simple hℓ.out hn hder ha''
  obtain ⟨r, t, hrt⟩ := exists_normalized hℓ.out hs hl hF hF'
  obtain ⟨z, hz, hz', he, _⟩ := hensel_lift hn hF hF'
  exact ⟨a, r, t, z, hd, hD, ⟨ha, ha'⟩, ha'', hsep, hz, hz', he, hrt⟩

namespace Place

theorem parameter_bound (h : Place ℓ d s x a r t z) :
    a.natAbs ≤ (d + 1) * ℓ ^ (2 * s) := by
  obtain ⟨ha, ha'⟩ := h.parameter
  rw [← Nat.cast_pow, ← Nat.cast_mul] at ha'
  exact (show a.natAbs ≤ d * ℓ ^ (2 * s) by omega).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem mass_bound (h : Place ℓ d s x a r t z) :
    mass (fibrePolynomial ℤ d a) ≤ ℓ ^ (fibreCost s * d) :=
  mass_fibre_le h.degree_pos h.degree_lt h.parameter_bound

theorem close (h : Place ℓ d s x a r t z) :
    (ℓ : ℤ_[ℓ]) ^ (2 * s) ∣ z - x := by
  rw [← toZModPow_zero_iff, map_sub, h.reduction, map_intCast, sub_self]

/-- The offset η = z−r has valuation exactly one. -/
theorem offset (h : Place ℓ d s x a r t z) :
    (ℓ : ℤ_[ℓ]) ∣ z - (r : ℤ_[ℓ]) ∧ ¬ (ℓ : ℤ_[ℓ]) ^ 2 ∣ z - (r : ℤ_[ℓ]) := by
  have hn : 0 < 2 * s := Nat.mul_pos (by decide) h.normalized.order
  have : Fact (1 < ℓ ^ (2 * s)) := ⟨one_lt_pow₀ hℓ.out.one_lt hn.ne'⟩
  constructor
  · have hnil : IsNilpotent (PadicInt.toZModPow (2 * s) (z - (r : ℤ_[ℓ]))) := by
      rw [map_sub, h.reduction, map_intCast]
      exact h.normalized.place.offset
    rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
    exact fun hu => hnil.not_isUnit (hu.map _)
  · intro h2
    have he := toZModPow_zero_iff.mpr h2
    rw [map_sub, map_intCast, sub_eq_zero] at he
    have hzero := congrArg (PadicInt.toZModPow 2) h.root
    rw [map_atRoot, he, atRoot_int, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    exact h.normalized.simple_divides (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hzero))

/-- The same scale is congruent to one at the exact lifted root. -/
theorem scale (h : Place ℓ d s x a r t z) :
    (ℓ : ℤ_[ℓ]) ^ (2 * s) ∣
      (multiplier (fibrePolynomial ℤ d a) r ℓ s : ℤ_[ℓ]) * t *
      atRoot (fibrePolynomial ℤ d a).derivative z ^ (2 * s) - 1 := by
  rw [← toZModPow_zero_iff, map_sub, map_mul, map_mul, map_natCast, map_intCast,
    map_pow, map_atRoot, h.reduction, h.normalized.normalization, map_one, sub_self]

end Place

end Consecutive.Flat
