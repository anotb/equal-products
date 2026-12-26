module

public import Runs.ElimExtract
public import Mathlib.Algebra.Polynomial.OfFn

/-!
# Extraction of a product from a bivariate polynomial

We use the outer variable for Y. A Casoratian of the coefficients in Y
eliminates all dependence on Y from the multipliers. For bounded m this
has linear cost in the degree D of X. This proves the fixed-length
elimination in the consecutive-products argument.
-/

@[expose] public section
namespace Consecutive.Elim
open Polynomial

variable {F : Type*} [Field F] {m D : ℕ}

/-- Translate only the coefficient variable. -/
noncomputable def shiftX (u : F) (B : Polynomial F[X]) : Polynomial F[X] :=
  B.map (taylorAlgHom u).toRingHom

@[simp] lemma coeff_shiftX (u : F) (B : Polynomial F[X]) (n : ℕ) :
    (shiftX u B).coeff n = taylor u (B.coeff n) := by
  rw [shiftX, coeff_map]
  rfl

theorem fixed_raw (B : Polynomial F[X]) (hB : B ≠ 0)
    (hX : ∀ j, (B.coeff j).natDegree ≤ D) (hY : B.natDegree ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F))) :
    ∃ PX PY : F[X], ∃ Q : Fin (m+1) → F[X],
      PX ≠ 0 ∧ PY ≠ 0 ∧ PX.natDegree ≤ (m+1)*D ∧ PY.natDegree ≤ m ∧
      (∀ i, (Q i).natDegree ≤ m*D) ∧
      C PX * PY.map C = ∑ j, C (Q j) * shiftX (j.val : F) B := by
  classical
  let v (i : Fin (m+1)) := B.coeff i.val
  have hv : ∃ i, v i ≠ 0 := ⟨⟨B.natDegree, by omega⟩, leadingCoeff_ne_zero.mpr hB⟩
  obtain ⟨PX, c, Q, hPX, ⟨i, hi⟩, hdx, hq, ht⟩ :=
    vector_extraction v hv (fun j => hX _) hchar
  refine ⟨PX, ofFn _ c, Q, hPX, ?_, hdx,
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) c), hq, ?_⟩
  · intro hz
    apply hi
    simpa [ofFn_coeff_eq_val_of_lt c i.isLt] using
      congrArg (fun a : F[X] => a.coeff i.val) hz
  · apply Polynomial.ext
    intro j
    rw [coeff_C_mul, coeff_map, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_shiftX]
    by_cases hj : j < m+1
    · rw [ofFn_coeff_eq_val_of_lt c hj, mul_comm, C_mul']
      exact (ht ⟨j, hj⟩).symm
    · rw [ofFn_coeff_eq_zero_of_ge c (by omega), coeff_eq_zero_of_natDegree_lt
        (p := B) (by omega : B.natDegree < j)]
      simp

/-- The fixed-length elimination in monic form. -/
theorem fixed (B : Polynomial F[X]) (hB : B ≠ 0)
    (hX : ∀ j, (B.coeff j).natDegree ≤ D) (hY : B.natDegree ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F))) :
    ∃ PX PY : F[X], ∃ Q : Fin (m+1) → F[X],
      PX.Monic ∧ PY.Monic ∧ PX.natDegree ≤ (m+1)*D ∧ PY.natDegree ≤ m ∧
      (∀ i, (Q i).natDegree ≤ m*D) ∧
      C PX * PY.map C = ∑ j, C (Q j) * shiftX (j.val : F) B := by
  obtain ⟨PX, PY, Q, hPX, hPY, hdx, hdy, hq, heq⟩ := fixed_raw B hB hX hY hchar
  let a := PX.leadingCoeff⁻¹
  let b := PY.leadingCoeff⁻¹
  refine ⟨PX * C a, PY * C b, fun i => Q i * C (a*b),
    monic_mul_leadingCoeff_inv hPX, monic_mul_leadingCoeff_inv hPY, ?_, ?_, ?_, ?_⟩
  · exact natDegree_mul_le.trans (by simpa using hdx)
  · exact natDegree_mul_le.trans (by simpa using hdy)
  · intro i
    exact natDegree_mul_le.trans (by simpa only [natDegree_C, add_zero] using hq i)
  · rw [map_mul, Polynomial.map_mul, map_C]
    calc
      _ = C (C (a*b)) * (C PX * PY.map C) := by rw [map_mul, map_mul]; ring
      _ = _ := by
        rw [heq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_mul]
        ring

end Consecutive.Elim
