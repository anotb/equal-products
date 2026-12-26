module

public import Runs.FlatMass
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# A bounded integral inverse modulo a power of X

The denominator is the (s+t−1)-st power of the constant coefficient. Truncation
after multiplying by the input gives an integer quotient whenever the first
coefficients vanish in the prescribed residue ring.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

/-- A scaled inverse of P^s modulo X^t. This is the binomial expansion of
`(P + (C (P.coeff 0) - P))^(s+t-1)`, stopping each branch when one power suffices. -/
theorem exists_inverse (P : ℤ[X]) (s t : ℕ) :
    ∃ U : ℤ[X],
      X ^ t ∣ C (P.coeff 0) ^ (s + t - 1) - P ^ s * U ∧
      mass U ≤ (1 + 2 * mass P) ^ (s + t - 1) := by
  let a := C (P.coeff 0)
  let Q := a - P
  have hX : X ∣ Q := by rw [X_dvd_iff]; simp only [Q, a, coeff_sub, coeff_C_zero, sub_self]
  have ha : mass a ≤ mass P := (mass_C _).le.trans (coeff_le_mass _ _)
  have hQ : mass Q ≤ 2 * mass P := by
    rw [two_mul]
    exact (mass_sub _ _).trans (Nat.add_le_add_right ha _)
  let K := 1 + 2 * mass P
  induction s generalizing t with
  | zero =>
    refine ⟨a ^ (0 + t - 1), by simp [a], ?_⟩
    exact (mass_pow _ _).trans (Nat.pow_le_pow_left (by omega : mass a ≤ 1 + 2 * mass P) _)
  | succ s ih =>
    induction t with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ t jh =>
      have el : s + (t + 1) - 1 = s + t := by omega
      have er : s + 1 + t - 1 = s + t := by omega
      have en : s + 1 + (t + 1) - 1 = s + t + 1 := by omega
      obtain ⟨U, hU, hUm⟩ := ih (t + 1)
      obtain ⟨V, hV, hVm⟩ := jh
      rw [el] at hU hUm
      rw [er] at hV hVm
      rw [en]
      refine ⟨U + Q * V, ?_, ?_⟩
      · have hx : X ^ (t + 1) ∣ Q * (a ^ (s + t) - P ^ (s + 1) * V) := by
          rw [pow_succ']
          exact mul_dvd_mul hX hV
        convert dvd_add (hU.mul_left P) hx using 1
        unfold Q a
        rw [pow_succ, pow_succ]
        ring
      · calc
          _ ≤ mass U + mass Q * mass V :=
            (mass_add _ _).trans (Nat.add_le_add_left (mass_mul _ _) _)
          _ ≤ K ^ (s + t) + 2 * mass P * K ^ (s + t) :=
            Nat.add_le_add hUm (Nat.mul_le_mul hQ hVm)
          _ = _ := by unfold K; rw [pow_succ', add_mul, one_mul]

/-- The polynomial of the low s coefficients divided by N, with no loss of mass. -/
theorem exists_scaled_trunc {P : ℤ[X]} {N s : ℕ} (hN : 0 < N)
    (h : X ^ s ∣ P.map (Int.castRingHom (ZMod N))) :
    ∃ Q : ℤ[X], X ^ s ∣ P - C (N : ℤ) * Q ∧ Q.natDegree ≤ s ∧ mass Q ≤ mass P := by
  classical
  have lift : ∀ i ∈ Finset.range s, ∃ a : ℤ, P.coeff i = (N : ℤ) * a := by
    intro i hi
    have hz := X_pow_dvd_iff.mp h i (Finset.mem_range.mp hi)
    rw [coeff_map, Int.coe_castRingHom] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  choose! a ha using lift
  let Q : ℤ[X] := ∑ i ∈ Finset.range s, monomial i (a i)
  refine ⟨Q, ?_, ?_, ?_⟩
  · apply X_pow_dvd_iff.mpr
    intro i hi
    have hi' := Finset.mem_range.mpr hi
    have hc : Q.coeff i = a i := by
      unfold Q
      simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', ite_eq_left hi']
    rw [coeff_sub, coeff_C_mul, hc, ha _ hi', sub_self]
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (Finset.mem_range.mp hi).le
  · refine (mass_sum _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range s, (P.coeff i).natAbs := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mass_monomial, ha i hi, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ hN
      _ ≤ mass P := by
        rw [mass_range (P := P) (n := max s P.natDegree + 1) (by omega)]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

end Consecutive.Flat
