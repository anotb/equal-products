module

public import Runs.FlatLocal

@[expose] public section

/-!
# An integer polynomial flat at both endpoints

The selected local modulus N divides |F(r)|^(2s−1). Only the complementary
factor D is used in the endpoint identity. No field discriminant enters.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

/-- The data of one simple local root with nilpotent offset. -/
structure LocalRoot (F : ℤ[X]) (r : ℤ) {N : ℕ} (α : ZMod N) : Prop where
  root : (F.map (Int.castRingHom (ZMod N))).eval α = 0
  simple : IsUnit ((F.derivative.map (Int.castRingHom (ZMod N))).eval α)
  offset : IsNilpotent (α - (r : ZMod N))

/-- Choose the positive complementary factor independent of the sign of F(r). -/
theorem exists_second_abs {F P : ℤ[X]} {s N D : ℕ}
    (hN : 0 < N) (hd : (F.coeff 0).natAbs ^ (2 * s - 1) = N * D)
    {x : ZMod N} (hx : IsNilpotent x)
    (hF : (F.map (Int.castRingHom (ZMod N))).eval x = 0)
    (hD : IsUnit ((F.map (Int.castRingHom (ZMod N))).derivative.eval x))
    (hP : (X - C x) ^ s ∣ P.map (Int.castRingHom (ZMod N))) :
    ∃ Q : ℤ[X], X ^ s ∣ C (D : ℤ) * P - F ^ s * Q ∧ Q.natDegree ≤ s ∧
      mass Q ≤ (1 + 2 * mass F) ^ (2 * s - 1) * mass P := by
  have habs : ((F.coeff 0) ^ (2 * s - 1)).natAbs = ((N : ℤ) * (D : ℤ)).natAbs := by
    rw [Int.natAbs_pow, hd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rcases Int.natAbs_eq_natAbs_iff.mp habs with hp | hm
  · exact exists_second hN hp hx hF hD hP
  · rw [← mul_neg] at hm
    obtain ⟨Q, hQ, hdQ, hmQ⟩ := exists_second hN hm hx hF hD hP
    refine ⟨-Q, ?_, by simpa using hdQ, by simpa using hmQ⟩
    convert dvd_neg.mpr hQ using 1
    rw [C_neg]
    ring

/-- Flatness certificate written over the integers. The second divisibility
implies the endpoint identity simultaneously in every ring over ℤ. -/
structure TwoPoint (F A G : ℤ[X]) (r y : ℤ) (s D : ℕ) : Prop where
  zero : X ^ s ∣ G
  lift : ∃ P : ℤ[X], Projection F A P s ∧
    (taylor r F) ^ s ∣ G - C (((-1 : ℤ) ^ (s - 1)) * D) * (taylor r P - C y)

section Endpoints

variable {F A G : ℤ[X]} {r y : ℤ} {s D : ℕ} {R : Type*} [CommRing R]

theorem TwoPoint.zero_map (h : TwoPoint F A G r y s D) (f : ℤ →+* R) :
    X ^ s ∣ G.map f := by
  simpa only [Polynomial.map_pow, map_X] using Polynomial.map_dvd f h.zero

theorem TwoPoint.endpoint (h : TwoPoint F A G r y s D) (f : ℤ →+* R)
    {α : R} (hα : (F.map f).eval α = 0) :
    (X - C (α - f r)) ^ s ∣ G.map f -
      C (((-1 : R) ^ (s - 1)) * D *
        ((F.derivative.map f).eval α ^ (2 * s) * (A.map f).eval α - f y)) := by
  obtain ⟨P, hP, hG⟩ := h.lift
  have hF : X - C (α - f r) ∣ (taylor r F).map f := by
    rw [map_taylor, dvd_iff_isRoot, IsRoot, taylor_eval_sub]
    exact hα
  have hg := Polynomial.map_dvd f hG
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, map_C,
    Polynomial.map_sub, map_taylor P, map_C, map_mul, map_pow, map_neg, map_one, map_natCast] at hg
  have ht := (pow_dvd_pow_of_dvd hF s).trans hg
  have hp := (hP.translated f hα (f r)).mul_left (C (((-1 : R) ^ (s - 1)) * D))
  convert dvd_add ht hp using 1
  rw [C_mul, C_sub]
  ring

end Endpoints

/-- The bound for a translate of F used throughout the second point. -/
def shiftMass (F : ℤ[X]) (r : ℤ) := (1 + r.natAbs) ^ F.natDegree * mass F

/-- Degree of the flattening polynomial. -/
def twoDegree (F : ℤ[X]) (s d : ℕ) :=
  max (degreeBound F s d) (s * F.natDegree + s)

/-- Explicit mass bound, linear in the input mass and the size of its proxy. -/
def twoMass (F : ℤ[X]) (r y : ℤ) (s d M : ℕ) :=
  let B := shiftMass F r
  (B ^ (2 * s - 1) + B ^ s * (1 + 2 * B) ^ (2 * s - 1)) *
    ((1 + r.natAbs) ^ (degreeBound F s d) * massBound F s d M + y.natAbs)


/-- The degree and mass charged to the two endpoint constraints. -/
private theorem two_estimates {F P Q : ℤ[X]} {s d dF D M B : ℕ}
    (hPd : P.natDegree ≤ d) (hFd : F.natDegree ≤ dF) (hQd : Q.natDegree ≤ s)
    (hPM : mass P ≤ M) (hFB : mass F ≤ B) (hD : D ≤ B ^ (2 * s - 1))
    (hQM : mass Q ≤ (1 + 2 * mass F) ^ (2 * s - 1) * mass P) :
    let G := C ((-1 : ℤ) ^ (s - 1)) * (C (D : ℤ) * P - F ^ s * Q)
    G.natDegree ≤ max d (s * dF + s) ∧
    mass G ≤ (B ^ (2 * s - 1) + B ^ s * (1 + 2 * B) ^ (2 * s - 1)) * M := by
  dsimp only
  constructor
  · exact (natDegree_C_mul_le _ _).trans (natDegree_sub_le_of_le
      ((natDegree_C_mul_le _ _).trans hPd)
      (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hFd) hQd))
  · refine (mass_mul _ _).trans ?_
    rw [mass_C, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, add_mul]
    refine (mass_sub _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (mass_mul _ _).trans (Nat.mul_le_mul ?_ hPM)
      rw [mass_C, Int.natAbs_natCast]
      exact hD
    · rw [mul_assoc]
      refine (mass_mul _ _).trans (Nat.mul_le_mul ((mass_pow _ _).trans
        (Nat.pow_le_pow_left hFB _)) (hQM.trans (Nat.mul_le_mul ?_ hPM)))
      exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hFB) 1) _

/-- The integral two-point construction. Any positive modulus N is allowed, with
`N * D = |F(r)|^(2s−1)`. The congruence is required only at the selected local root. -/
theorem exists_twoPoint {F A : ℤ[X]} {r y : ℤ} {s N D d M : ℕ} {α : ZMod N}
    (hA : A.natDegree ≤ d) (hM : mass A ≤ M)
    (hN : 0 < N) (hd : (F.eval r).natAbs ^ (2 * s - 1) = N * D)
    (hα : LocalRoot F r α)
    (hy : (F.derivative.map (Int.castRingHom (ZMod N))).eval α ^ (2 * s) *
      (A.map (Int.castRingHom (ZMod N))).eval α = (y : ZMod N)) :
    ∃ G : ℤ[X], TwoPoint F A G r y s D ∧
      G.natDegree ≤ twoDegree F s d ∧ mass G ≤ twoMass F r y s d M := by
  let f := Int.castRingHom (ZMod N)
  let x := α - f r
  obtain ⟨P, hP, hPd, hPM⟩ := exists_first F A s hA hM
  let T := taylor r F
  let V := taylor r P - C y
  have hT : (T.map f).eval x = 0 := by
    unfold T x
    rw [map_taylor, taylor_eval_sub]
    exact hα.root
  have hD : IsUnit ((T.map f).derivative.eval x) := by
    unfold T x
    rw [map_taylor, taylor_apply, derivative_comp, derivative_add, derivative_X,
      derivative_C, add_zero, one_mul, ← taylor_apply, taylor_eval_sub, derivative_map]
    exact hα.simple
  have hV : (X - C x) ^ s ∣ V.map f := by
    unfold V x
    rw [Polynomial.map_sub, map_taylor, map_C]
    have ht := hP.translated f hα.root (f r)
    rw [hy] at ht
    exact ht
  have hd' : (T.coeff 0).natAbs ^ (2 * s - 1) = N * D := by
    unfold T
    rw [taylor_coeff_zero]
    exact hd
  obtain ⟨Q, hQ, hQd, hQM⟩ := exists_second_abs hN hd' hα.offset hT hD hV
  let G := C ((-1 : ℤ) ^ (s - 1)) * (C (D : ℤ) * V - T ^ s * Q)
  refine ⟨G, ⟨hQ.mul_left _, P, hP, ?_⟩, ?_⟩
  · change T ^ s ∣ G - C (((-1 : ℤ) ^ (s - 1)) * D) * V
    unfold G
    rw [C_mul, mul_sub, mul_assoc, sub_right_comm, sub_self, zero_sub, dvd_neg]
    exact (dvd_mul_right _ _).mul_left _
  · have hVd : V.natDegree ≤ degreeBound F s d := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_taylor]
        exact hPd
      · simp
    have hVM : mass V ≤ (1 + r.natAbs) ^ (degreeBound F s d) * massBound F s d M +
        y.natAbs := by
      exact (mass_sub _ _).trans (Nat.add_le_add ((mass_taylor P r).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hPd) hPM)) (mass_C _).le)
    have hD' : D ≤ shiftMass F r ^ (2 * s - 1) := by
      apply (Nat.le_mul_of_pos_left D hN).trans
      rw [← hd]
      exact Nat.pow_le_pow_left (eval_le_mass F r) _
    exact two_estimates hVd (natDegree_taylor F r).le hQd hVM (mass_taylor F r) hD' hQM

end Consecutive.Flat
