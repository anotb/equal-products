module

public import Runs.FlatTwo
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# Selecting the center and normalizing a projective label

Given a simple root modulo ℓ^(2s), choose one center r and one scale t,
common to every raw input polynomial. The integer multiplier is
D₀ · (s!)^(s−1), where D₀ is the part of |F(r)|^(2s−1) prime to ℓ.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

/-- Evaluate an integer polynomial in an arbitrary commutative ring. -/
abbrev atRoot (P : ℤ[X]) {R : Type*} [CommRing R] (x : R) :=
  (P.map (Int.castRingHom R)).eval x

theorem map_atRoot {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : ℤ[X]) (x : R) : f (atRoot P x) = atRoot P (f x) := by
  unfold atRoot
  rw [← eval_map_apply, Polynomial.map_map,
    show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

theorem LocalRoot.map {F : ℤ[X]} {r : ℤ} {N M : ℕ} {α : ZMod N}
    (h : LocalRoot F r α) (f : ZMod N →+* ZMod M) : LocalRoot F r (f α) := by
  constructor
  · change atRoot F (f α) = 0
    rw [← map_atRoot, show atRoot F α = 0 from h.root, map_zero]
  · change IsUnit (atRoot F.derivative (f α))
    rw [← map_atRoot]
    exact h.simple.map f
  · simpa only [map_sub, map_intCast] using h.offset.map f

theorem nilpotent_of_reduction {ℓ n : ℕ} {u : ZMod (ℓ ^ n)}
    (f : ZMod (ℓ ^ n) →+* ZMod ℓ) (h : f u = 0) : IsNilpotent u := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨b, rfl⟩ := h
  refine ⟨n, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- Translate the local root by ℓ modulo ℓ². The resulting center makes F(r)
exactly divisible by ℓ to order one, and differs from the root by a nilpotent. -/
theorem exists_center {F : ℤ[X]} {ℓ n : ℕ} (hℓ : 1 < ℓ) (hn : 2 ≤ n)
    {α : ZMod (ℓ ^ n)} (hF : atRoot F α = 0) (hD : IsUnit (atRoot F.derivative α)) :
    ∃ r : ℤ, 0 ≤ r ∧ r < (ℓ : ℤ) ^ 2 ∧ LocalRoot F r α ∧
      ℓ ∣ (F.eval r).natAbs ∧ ¬ ℓ ^ 2 ∣ (F.eval r).natAbs := by
  have : NeZero ℓ := ⟨by omega⟩
  let f := ZMod.castHom (pow_dvd_pow ℓ hn) (ZMod (ℓ ^ 2))
  let g := ZMod.castHom (dvd_pow_self ℓ (by decide : 2 ≠ 0)) (ZMod ℓ)
  let β := f α
  let z := β + (ℓ : ZMod (ℓ ^ 2))
  let r := (z.val : ℤ)
  have hr : (r : ZMod (ℓ ^ 2)) = z := by
    unfold r
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hβ : atRoot F β = 0 := by
    unfold β
    rw [← map_atRoot, hF, map_zero]
  have hβ' : IsUnit (atRoot F.derivative β) := by
    unfold β
    rw [← map_atRoot]
    exact hD.map _
  have hv : (↑(F.eval r) : ZMod (ℓ ^ 2)) = atRoot F.derivative β * ℓ := by
    have hsq : (ℓ : ZMod (ℓ ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    change Int.castRingHom _ (F.eval r) = _
    rw [← eval_map_apply, show Int.castRingHom _ r = z from hr]
    unfold z
    unfold atRoot at hβ
    rw [eval_add_of_sq_eq_zero _ _ _ hsq, derivative_map, hβ, zero_add]
  have hoff : IsNilpotent (α - (r : ZMod (ℓ ^ n))) := by
    apply nilpotent_of_reduction (g.comp f)
    rw [RingHom.comp_apply, map_sub, map_intCast, hr]
    change g (β - (β + ↑ℓ)) = 0
    rw [map_sub, map_add, map_natCast, ZMod.natCast_self, add_zero, sub_self]
  refine ⟨r, by unfold r; omega, ?_, ⟨hF, hD, hoff⟩, ?_, ?_⟩
  · unfold r
    exact_mod_cast ZMod.val_lt z
  · have h := congrArg g hv
    rw [map_intCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  · intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (F.eval r) (ℓ ^ 2)).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
    rw [hv, hβ'.mul_right_eq_zero, ZMod.natCast_eq_zero_iff] at hz
    have hl : ℓ ^ 1 < ℓ ^ 2 := Nat.pow_lt_pow_right hℓ (by decide)
    rw [pow_one] at hl
    exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) hz)


/-- The complementary denominator D₀ used for the integral polynomial. -/
def denominator (F : ℤ[X]) (r : ℤ) (ℓ s : ℕ) :=
  ((F.eval r).natAbs / ℓ) ^ (2 * s - 1)

/-- The full projective multiplier before the small normalizing factor t. -/
def multiplier (F : ℤ[X]) (r : ℤ) (ℓ s : ℕ) :=
  denominator F r ℓ s * s.factorial ^ (s - 1)

theorem denominator_eq {F : ℤ[X]} {r : ℤ} {ℓ : ℕ} (s : ℕ)
    (h : ℓ ∣ (F.eval r).natAbs) :
    (F.eval r).natAbs ^ (2 * s - 1) = ℓ ^ (2 * s - 1) * denominator F r ℓ s := by
  rw [denominator, ← mul_pow, Nat.mul_div_cancel' h]

theorem denominator_coprime {F : ℤ[X]} {r : ℤ} {ℓ : ℕ} (s : ℕ)
    (hℓ : ℓ.Prime) (h : ℓ ∣ (F.eval r).natAbs) (h2 : ¬ ℓ ^ 2 ∣ (F.eval r).natAbs) :
    ℓ.Coprime (denominator F r ℓ s) := by
  apply Nat.Coprime.pow_right
  apply hℓ.coprime_iff_not_dvd.mpr
  intro ht
  apply h2
  rw [sq]
  simpa only [Nat.mul_div_cancel' h] using (mul_dvd_mul_left ℓ ht)

theorem multiplier_coprime {F : ℤ[X]} {r : ℤ} {ℓ s : ℕ}
    (hℓ : ℓ.Prime) (hs : s < ℓ) (h : ℓ ∣ (F.eval r).natAbs) (h2 : ¬ ℓ ^ 2 ∣ (F.eval r).natAbs) :
    ℓ.Coprime (multiplier F r ℓ s) :=
  (denominator_coprime s hℓ h h2).mul_right
    (Nat.Coprime.pow_right _ (hℓ.coprime_factorial_of_lt hs))

theorem positive_representative {N : ℕ} (hN : 0 < N) (z : ZMod N) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ (N : ℤ) ∧ (t : ZMod N) = z := by
  have : NeZero N := ⟨hN.ne'⟩
  by_cases h : z = 0
  · exact ⟨N, by omega, le_rfl, by rw [Int.cast_natCast, ZMod.natCast_self, h]⟩
  have hn := (ZMod.val_eq_zero z).not.mpr h
  have ht := z.val_lt
  exact ⟨z.val, by omega, by omega, by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

/-- Conditions on a single center and scale, fixed before choosing any raw labels. -/
structure Normalized (F : ℤ[X]) (ℓ s : ℕ) (α : ZMod (ℓ ^ (2 * s))) (r t : ℤ) : Prop where
  prime : ℓ.Prime
  order : 0 < s
  large : s < ℓ
  center : 0 ≤ r ∧ r < (ℓ : ℤ) ^ 2
  scale : 1 ≤ t ∧ t ≤ (ℓ : ℤ) ^ (2 * s)
  place : LocalRoot F r α
  divides : ℓ ∣ (F.eval r).natAbs
  simple_divides : ¬ ℓ ^ 2 ∣ (F.eval r).natAbs
  normalization : (multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) * t *
    atRoot F.derivative α ^ (2 * s) = 1

theorem exists_normalized {F : ℤ[X]} {ℓ s : ℕ} (hℓ : ℓ.Prime) (hs : 0 < s) (hl : s < ℓ)
    {α : ZMod (ℓ ^ (2 * s))} (hF : atRoot F α = 0) (hD : IsUnit (atRoot F.derivative α)) :
    ∃ r t : ℤ, Normalized F ℓ s α r t := by
  obtain ⟨r, hr, hr', hα, h, h2⟩ := exists_center hℓ.one_lt (by omega : 2 ≤ 2 * s) hF hD
  have hM : IsUnit (multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (Nat.Coprime.pow_right _ (multiplier_coprime hℓ hl h h2).symm)
  obtain ⟨u, hu⟩ := (hM.mul (hD.pow (2 * s))).exists_right_inv
  obtain ⟨t, ht, ht', ht''⟩ := positive_representative (pow_pos hℓ.pos _) u
  refine ⟨r, t, hℓ, hs, hl, ⟨hr, hr'⟩, ⟨ht, ?_⟩, hα, h, h2, ?_⟩
  · simpa only [Nat.cast_pow] using ht'
  · rw [ht'', mul_right_comm]
    exact hu


section Group

variable {F : ℤ[X]} {ℓ s : ℕ} {α : ZMod (ℓ ^ (2 * s))} {r t : ℤ}

theorem Normalized.coprime (h : Normalized F ℓ s α r t) :
    ℓ.Coprime (multiplier F r ℓ s) :=
  multiplier_coprime h.prime h.large h.divides h.simple_divides

theorem Normalized.denominator_pos (h : Normalized F ℓ s α r t) :
    0 < denominator F r ℓ s := by
  have hn := h.prime.coprime_iff_not_dvd.mp
    (denominator_coprime s h.prime h.divides h.simple_divides)
  exact Nat.pos_of_ne_zero (fun hz => hn (hz ▸ dvd_zero _))

theorem Normalized.multiplier_pos (h : Normalized F ℓ s α r t) :
    0 < multiplier F r ℓ s :=
  Nat.mul_pos h.denominator_pos (pow_pos (Nat.factorial_pos _) _)

theorem Normalized.denominator_le (h : Normalized F ℓ s α r t) :
    denominator F r ℓ s ≤ shiftMass F r ^ (2 * s - 1) := by
  apply (Nat.le_mul_of_pos_left _ (pow_pos h.prime.pos (2 * s - 1))).trans
  rw [← denominator_eq s h.divides]
  exact Nat.pow_le_pow_left (eval_le_mass F r) _

/-- For each input A, obtain a small proxy y and the integral endpoint polynomial G.
The same r, t, denominator and projective multiplier apply to every A. -/
theorem Normalized.flatten (h : Normalized F ℓ s α r t) (A : ℤ[X]) :
    ∃ (y : ℤ) (G : ℤ[X]),
      0 ≤ y ∧ y < (ℓ : ℤ) ^ (2 * s) ∧
      atRoot F.derivative α ^ (2 * s) * atRoot (C t * A) α = (y : ZMod (ℓ ^ (2 * s))) ∧
      (multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) * y = atRoot A α ∧
      TwoPoint F (C t * A) G r y s (denominator F r ℓ s) ∧
      G.natDegree ≤ twoDegree F s A.natDegree ∧
      mass G ≤ twoMass F r y s A.natDegree (t.natAbs * mass A) := by
  have : NeZero ℓ := ⟨h.prime.ne_zero⟩
  let z := atRoot F.derivative α ^ (2 * s) * atRoot (C t * A) α
  let y := (z.val : ℤ)
  have hy : atRoot F.derivative α ^ (2 * s) * atRoot (C t * A) α =
      (y : ZMod (ℓ ^ (2 * s))) := by
    unfold y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let f := ZMod.castHom (pow_dvd_pow ℓ (Nat.sub_le (2 * s) 1)) (ZMod (ℓ ^ (2 * s - 1)))
  have hy' := congrArg f hy
  rw [map_mul, map_pow, map_atRoot, map_atRoot, map_intCast] at hy'
  have hM : mass (C t * A) ≤ t.natAbs * mass A := by simpa only [mass_C] using mass_mul (C t) A
  obtain ⟨G, hG, hGd, hGM⟩ := exists_twoPoint (natDegree_C_mul_le _ _) hM
    (pow_pos h.prime.pos _) (denominator_eq s h.divides) (h.place.map f) hy'
  refine ⟨y, G, by unfold y; omega, ?_, hy, ?_, hG, hGd, hGM⟩
  · unfold y
    exact_mod_cast ZMod.val_lt z
  · have ht : atRoot (C t * A) α = t * atRoot A α := by
      unfold atRoot
      rw [Polynomial.map_mul, map_C, eval_mul, eval_C]
      rfl
    rw [← hy, ht]
    calc
      _ = ((multiplier F r ℓ s : ZMod (ℓ ^ (2 * s))) * t *
          atRoot F.derivative α ^ (2 * s)) * atRoot A α := by ring
      _ = _ := by rw [h.normalization, one_mul]

end Group

/-- Signed endpoint in the form used by the integral horizontal curve. -/
theorem TwoPoint.scaled_endpoint {F A G : ℤ[X]} {r t y : ℤ} {s D : ℕ}
    (h : TwoPoint F (C t * A) G r y s D) {R : Type*} [CommRing R]
    (f : ℤ →+* R) {α : R} (hα : (F.map f).eval α = 0) :
    (X - C (α - f r)) ^ s ∣ G.map f -
      C (((-1 : R) ^ (s - 1)) * D *
        (f t * (F.derivative.map f).eval α ^ (2 * s) * (A.map f).eval α - f y)) := by
  have ht := h.endpoint f hα
  rw [Polynomial.map_mul, map_C, eval_mul, eval_C, ← mul_assoc, mul_comm _ (f t)] at ht
  exact ht

end Consecutive.Flat
