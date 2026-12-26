module

public import Runs.FlatFilter
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-!
# Integral flattening at every root

For any integer polynomials F and A, the polynomial (F')^(2s) A may be corrected
by multiples of F to make every positive Hasse derivative of order below s vanish
modulo F. The final coefficient bound remains linear in the coefficient mass of A.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

/-- The first potentially nonzero jet of a correction divisible by F^h. -/
theorem hasse_pow_mul_mod {R : Type*} [CommRing R] (F A : R[X]) {k h : ℕ} (hkh : k ≤ h) :
    F ∣ hasseDeriv k (F ^ h * A) - if k = h then F.derivative ^ h * A else 0 := by
  induction h generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    simp [hk]
  | succ h ih =>
    cases k with
    | zero => simp [pow_succ', mul_assoc]
    | succ k =>
      rw [pow_succ', mul_assoc, hasseDeriv_mul]
      let target := if k + 1 = h + 1 then F.derivative ^ (h + 1) * A else 0
      have hmem : (1, k) ∈ Finset.antidiagonal (k + 1) :=
        Finset.mem_antidiagonal.mpr (Nat.add_comm 1 k)
      have hsum : ∑ ij ∈ Finset.antidiagonal (k + 1),
          (if (1, k) = ij then target else 0) = target := by
        rw [Finset.sum_ite_eq, ite_eq_left hmem]
      change F ∣ _ - target
      rw [← hsum, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro ⟨i, j⟩ hij
      have he : i + j = k + 1 := Finset.mem_antidiagonal.mp hij
      by_cases hi : i = 0
      · simp [hi]
      by_cases hi1 : i = 1
      · have hj : j = k := by omega
        subst i j
        have H := (ih (k := k) (by omega)).mul_left F.derivative
        simpa only [hasseDeriv_one, ite_true, target, Nat.succ.injEq, pow_succ', mul_sub,
          mul_ite, mul_zero, mul_assoc] using H
      · have hj : j < h := by omega
        have H := ih hj.le
        rw [ite_eq_right hj.ne, sub_zero] at H
        rw [ite_eq_right (by simp [Ne.symm hi1]), sub_zero]
        exact H.mul_left _

/-- Degree charged for a single correction step. -/
def stepDegree (F : ℤ[X]) (s : ℕ) := 2 * s * F.natDegree

/-- Degree after at most s corrections including the initial projection. -/
def degreeBound (F : ℤ[X]) (s d : ℕ) := d + (s + 1) * stepDegree F s

/-- Multiplicative cost of all factors and a single differentiated input. -/
def blockCost (F : ℤ[X]) (s D : ℕ) :=
  ((s + 1) * factorMass F) ^ (2 * s) * 2 ^ D

/-- Explicit mass bound. The input height enters only through a linear factor. -/
def massBound (F : ℤ[X]) (s d M : ℕ) :=
  (1 + blockCost F s (degreeBound F s d)) ^ (s + 1) * M

/-- A single block in the integral correction. -/
theorem filtered_block (F B : ℤ[X]) {h s d D M : ℕ} (hh : h ≤ s)
    (hB : B.natDegree ≤ d) (hd : d ≤ D) (hM : mass B ≤ M) :
    Filtered F s (F ^ h * (F.derivative ^ (2 * s - 2 * h) * B)) (2 * s)
      (d + stepDegree F s) (blockCost F s D * M) := by
  let b := 2 * s - 2 * h
  have he : h * 2 + (b * 1 + 0) = 2 * s := by unfold b; omega
  have he' : h + b ≤ 2 * s := by unfold b; omega
  have hraw := (Filtered.raw F B s).mono hB
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hB.trans hd)) hM)
  have hblock := (filtered_self F s).pow_mul ((filtered_derivative F s).pow_mul hraw b) h
  rw [he] at hblock
  refine hblock.mono ?_ ?_
  · unfold stepDegree
    calc
      _ = d + (h + b) * F.natDegree := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ he') _
  · unfold blockCost
    let B₀ := (s + 1) * factorMass F
    have hb : 0 < B₀ := Nat.mul_pos (Nat.succ_pos _) (one_le_factorMass F)
    calc
      _ = B₀ ^ (h + b) * (2 ^ D * M) := by rw [pow_add, mul_assoc]
      _ ≤ B₀ ^ (2 * s) * (2 ^ D * M) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb he')
      _ = _ := (mul_assoc _ _ _).symm


/-- Build n successive corrections while retaining enough weight for the next one. -/
private theorem exists_corrected (F A : ℤ[X]) {s d M : ℕ}
    (hA : A.natDegree ≤ d) (hM : mass A ≤ M) (n : ℕ) (hn : n ≤ s) :
    ∃ P : ℤ[X],
      Filtered F s P (2 * s) (d + (n + 1) * stepDegree F s)
        ((1 + blockCost F s (degreeBound F s d)) ^ (n + 1) * M) ∧
      F ∣ P - F.derivative ^ (2 * s) * A ∧
      ∀ k : ℕ, 0 < k → k ≤ n → F ∣ hasseDeriv k P := by
  let D := degreeBound F s d
  let K := blockCost F s D
  induction n with
  | zero =>
    have hD : d ≤ D := Nat.le_add_right _ _
    have h := filtered_block F A (Nat.zero_le s) hA hD hM
    simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero] at h
    refine ⟨F.derivative ^ (2 * s) * A, h.mono ?_ ?_, by simp, fun k hk hk' => by omega⟩
    · simp
    · rw [pow_one]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  | succ n ih =>
    obtain ⟨P, hP, hval, hjet⟩ := ih (by omega)
    let h := n + 1
    let e := d + (n + 1) * stepDegree F s
    let N := (1 + K) ^ (n + 1) * M
    have he : e ≤ D := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : n + 1 ≤ s + 1)) d
    obtain ⟨B, hB, hBd, hBM⟩ := hP.jet h hn (2 * s - h) le_rfl
    let R := F.derivative ^ (2 * s - 2 * h) * B
    have hblock : Filtered F s (F ^ h * R) (2 * s) (e + stepDegree F s) (K * N) :=
      filtered_block F B hn hBd he hBM
    refine ⟨P - F ^ h * R, ?_, ?_, ?_⟩
    · have h' := (hP.mono (Nat.le_add_right e (stepDegree F s)) le_rfl).sub hblock
      refine h'.mono ?_ ?_
      · unfold e
        rw [Nat.succ_mul (n + 1), add_assoc]
      · change N + K * N ≤ (1 + K) ^ (n + 1 + 1) * M
        rw [pow_succ', mul_assoc, add_mul, one_mul]
    · rw [sub_right_comm]
      exact dvd_sub hval (dvd_mul_of_dvd_left (dvd_pow_self F (show h ≠ 0 by unfold h; omega)) _)
    · intro k hk hkh
      rw [map_sub]
      have H := hasse_pow_mul_mod F R (k := k) (h := h) hkh
      by_cases heq : k = h
      · subst k
        rw [ite_eq_left rfl] at H
        have eq : F.derivative ^ h * R = F.derivative ^ (2 * s - h) * B := by
          unfold R
          rw [← mul_assoc, ← pow_add, show h + (2 * s - 2 * h) = 2 * s - h by unfold h; omega]
        rw [eq] at H
        simpa only [sub_sub_sub_cancel_right] using dvd_sub hB H
      · rw [ite_eq_right heq, sub_zero] at H
        exact dvd_sub (hjet k hk (by unfold h at heq; omega)) H

/-- A projective lift which has constant Taylor expansion through order s−1
at every root of F over every commutative ring. -/
structure Projection (F A P : ℤ[X]) (s : ℕ) : Prop where
  value : F ∣ P - F.derivative ^ (2 * s) * A
  jets : ∀ k : ℕ, 0 < k → k < s → F ∣ hasseDeriv k P

/-- First point of the flattening construction, with explicit height and degree. -/
theorem exists_first (F A : ℤ[X]) (s : ℕ) {d M : ℕ}
    (hA : A.natDegree ≤ d) (hM : mass A ≤ M) :
    ∃ P : ℤ[X], Projection F A P s ∧
      P.natDegree ≤ degreeBound F s d ∧ mass P ≤ massBound F s d M := by
  obtain ⟨P, hP, hval, hjet⟩ := exists_corrected F A hA hM s le_rfl
  exact ⟨P, ⟨hval, fun k hk hks => hjet k hk hks.le⟩, hP.degree, hP.size⟩

theorem exists_first_scaled (F A : ℤ[X]) (t : ℤ) (s : ℕ) :
    ∃ P : ℤ[X], Projection F (C t * A) P s ∧
      P.natDegree ≤ degreeBound F s A.natDegree ∧
      mass P ≤ massBound F s A.natDegree (t.natAbs * mass A) := by
  apply exists_first
  · exact natDegree_C_mul_le _ _
  · simpa only [mass_C] using mass_mul (C t) A


section Evaluation

variable {R : Type*} [CommRing R] {F A P : ℤ[X]} {s : ℕ}

theorem Projection.eval (h : Projection F A P s) (f : ℤ →+* R) {α : R}
    (hα : (F.map f).eval α = 0) :
    (P.map f).eval α = (F.derivative.map f).eval α ^ (2 * s) * (A.map f).eval α := by
  have hd := Polynomial.map_dvd f h.value
  have hz := eval_eq_zero_of_dvd_of_eval_eq_zero hd hα
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    eval_sub, eval_mul, eval_pow, sub_eq_zero] using hz

theorem Projection.eval_hasse (h : Projection F A P s) (f : ℤ →+* R) {α : R}
    (hα : (F.map f).eval α = 0) {k : ℕ} (hk : 0 < k) (hks : k < s) :
    (hasseDeriv k (P.map f)).eval α = 0 := by
  rw [hasseDeriv_map]
  exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd f (h.jets k hk hks)) hα

/-- Flatness at any root after translating the variable by an arbitrary offset r. -/
theorem Projection.translated (h : Projection F A P s) (f : ℤ →+* R) {α : R}
    (hα : (F.map f).eval α = 0) (r : R) :
    (X - C (α - r)) ^ s ∣
      taylor r (P.map f) - C ((F.derivative.map f).eval α ^ (2 * s) * (A.map f).eval α) := by
  rw [X_sub_C_pow_dvd_iff, ← taylor_apply, map_sub, taylor_taylor,
    sub_add_cancel, taylor_C, X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub]
  by_cases h0 : k = 0
  · rw [h0, taylor_coeff_zero, h.eval f hα, coeff_C_zero, sub_self]
  · rw [taylor_coeff, h.eval_hasse f hα (by omega) hk, coeff_C_of_ne_zero h0, sub_self]

end Evaluation

end Consecutive.Flat
