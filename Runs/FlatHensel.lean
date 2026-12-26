module

public import Runs.FlatPrime
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

/-!
# Full-precision Hensel lifting

The local Hensel theorem produces a root in the correct residue class modulo ℓ.
In the finite residue ring, two roots differing by a nilpotent agree whenever
one is simple. This recovers the full congruence modulo ℓ^n.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

theorem simple_root_unique {R : Type*} [CommRing R] {F : R[X]} {x y : R}
    (hx : F.eval x = 0) (hD : IsUnit (F.derivative.eval x)) (hy : F.eval y = 0)
    (hn : IsNilpotent (x - y)) : y = x := by
  obtain ⟨H, hH⟩ := dvd_iff_isRoot.mpr (show F.IsRoot x from hx)
  have hu : IsUnit ((taylor y H).eval (x - y)) := by
    rw [taylor_eval_sub]
    rw [hH, derivative_mul] at hD
    simpa using hD
  have hv := unit_coeff_zero hn hu
  rw [taylor_coeff_zero] at hv
  rw [hH, eval_mul, eval_sub, eval_X, eval_C, hv.mul_left_eq_zero, sub_eq_zero] at hy
  exact hy

variable {ℓ n : ℕ} [hℓ : Fact ℓ.Prime]

theorem toZModPow_zero_iff {x : ℤ_[ℓ]} :
    PadicInt.toZModPow n x = 0 ↔ (ℓ : ℤ_[ℓ]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem norm_lt_of_reduces_to_zero {x : ℤ_[ℓ]} (hn : 0 < n)
    (hx : PadicInt.toZModPow n x = 0) : ‖x‖ < 1 :=
  (PadicInt.norm_lt_one_iff_dvd _).mpr
    ((dvd_pow_self _ hn.ne').trans (toZModPow_zero_iff.mp hx))

theorem nilpotent_of_norm_lt {x : ℤ_[ℓ]} (hx : ‖x‖ < 1) (n : ℕ) :
    IsNilpotent (PadicInt.toZModPow n x) := by
  obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hx
  refine ⟨n, ?_⟩
  rw [hu, map_mul, map_natCast, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

theorem unit_of_reduces_to_unit {x : ℤ_[ℓ]} (hn : 0 < n)
    (hx : IsUnit (PadicInt.toZModPow n x)) : IsUnit x := by
  have : Fact (1 < ℓ ^ n) := ⟨one_lt_pow₀ hℓ.out.one_lt hn.ne'⟩
  by_contra h
  exact (nilpotent_of_norm_lt (PadicInt.not_isUnit_iff.mp h) n).not_isUnit hx

/-- Lift a simple residue root at arbitrary positive precision, retaining
that precision and the derivative unit. The lift in this class is unique. -/
theorem hensel_lift {F : ℤ[X]} {α : ZMod (ℓ ^ n)} (hn : 0 < n)
    (hF : atRoot F α = 0) (hD : IsUnit (atRoot F.derivative α)) :
    ∃ z : ℤ_[ℓ], atRoot F z = 0 ∧ IsUnit (atRoot F.derivative z) ∧
      PadicInt.toZModPow n z = α ∧
      ∀ w : ℤ_[ℓ], atRoot F w = 0 → PadicInt.toZModPow n w = α → w = z := by
  let g : ℤ_[ℓ] →+* ZMod (ℓ ^ n) := PadicInt.toZModPow n
  let x : ℤ_[ℓ] := α.val
  have hx : g x = α := by
    unfold x
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hxF : g (atRoot F x) = 0 := by rw [map_atRoot, hx, hF]
  have hxD : IsUnit (g (atRoot F.derivative x)) := by rw [map_atRoot, hx]; exact hD
  have hval := norm_lt_of_reduces_to_zero hn hxF
  have hder := PadicInt.isUnit_iff.mp (unit_of_reduces_to_unit hn hxD)
  have h : ‖atRoot F x‖ < ‖atRoot F.derivative x‖ ^ 2 := by
    rw [hder, one_pow]
    exact hval
  have hae (P : ℤ[X]) (w : ℤ_[ℓ]) : aeval w P = atRoot P w := by
    rw [← eval_map_algebraMap, algebraMap_int_eq]
  have hh : ‖aeval x F‖ < ‖aeval x F.derivative‖ ^ 2 := by
    rw [hae, hae]
    exact h
  obtain ⟨z, hz, hzx, hzD, huniq⟩ := hensels_lemma hh
  simp only [hae, hder] at hz hzx hzD huniq
  refine ⟨z, hz, PadicInt.isUnit_iff.mpr hzD, ?_, ?_⟩
  · have hz' : atRoot F (g z) = 0 := by rw [← map_atRoot, hz, map_zero]
    have hn' : IsNilpotent (α - g z) := by
      rw [← hx, ← map_sub]
      apply nilpotent_of_norm_lt
      rwa [norm_sub_rev]
    apply simple_root_unique hF _ hz' hn'
    rw [derivative_map]
    exact hD
  · intro w hw hw'
    apply huniq w hw
    apply norm_lt_of_reduces_to_zero hn
    rw [map_sub, hw', hx, sub_self]

end Consecutive.Flat
