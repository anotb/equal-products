module

public import Runs.DecodePair
public import Runs.DecodeEncode

/-!
# Simultaneous interpolation on weighted sets of ordinary rows

A product of linear factors separates one point from all the other
targets. Raising to the power J+1 kills the unwanted jets. The jet at the
chosen point is normalized by a geometric series of total degree at most J.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K Λ τ : Type*} [Field K] {J : ℕ} {v : σ → ℝ}

/-- All monomials of weighted degree at most the budget. -/
def rowset [Finite σ] (hv : ∀ i, 0 < v i) (L : ℝ) : Finset (σ →₀ ℕ) :=
  (show {m : σ →₀ ℕ | weight v m ≤ L}.Finite from finite_weight_le hv L).toFinset

@[simp] theorem mem_rowset [Finite σ] (hv : ∀ i, 0 < v i) {L : ℝ} {m : σ →₀ ℕ} :
    m ∈ rowset hv L ↔ weight v m ≤ L := by
  simp [rowset]

theorem support_rowset [Finite σ] {R : Type*} [CommSemiring R] (hv : ∀ i, 0 < v i)
    {L : ℝ} {f : MvPolynomial σ R} (hf : Deg v L f) : f.support ⊆ rowset hv L :=
  fun i hi => (mem_rowset hv).mpr (hf i hi)

theorem coeff_pow_vanish {f : MvPolynomial σ K} (h : constantCoeff f = 0)
    (g : MvPolynomial σ K) (k : Mon σ J) : coeff k.val (f^(J+1)*g) = 0 := by
  have ha := OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul
    ({()} : Finset Unit) (fun _ => f) (fun _ => J+1) g k.val k.le
  simpa only [Finset.prod_singleton, h, Nat.add_sub_cancel_left, pow_one, zero_dvd_iff] using ha

theorem coeff_mul_trunc (f g : MvPolynomial σ K) (k : Mon σ J) :
    coeff k.val (f * keep (fun m : σ →₀ ℕ => m.degree ≤ J) g) =
      coeff k.val (f * g) := by
  classical
  rw [coeff_mul_apply, coeff_mul_apply]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
  have he : i+j = k.val := Finset.mem_antidiagonal.mp hij
  have h : j.degree ≤ J := by
    have hd := k.le
    rw [← he, map_add] at hd
    exact le_trans (Nat.le_add_left ..) hd
  exact congrArg (fun t => coeff i f * t) ((coeff_keep _ _ _).trans (ite_eq_left h))

/-- Solve all jet equations at one point, including division by a multiplier. -/
theorem local_selector {f : MvPolynomial σ K} {x : σ → K}
    (hx : eval x f ≠ 0) (m : Mon σ J) :
    ∃ V : MvPolynomial σ K, V.totalDegree ≤ J ∧
      ∀ k : Mon σ J, coeff k.val (translate x (f*V)) =
        coeff k.val (monomial m.val (1 : K)) := by
  classical
  let a := (eval x f)⁻¹
  let r := 1 - translate x f * C a
  have hr : constantCoeff r = 0 := by
    simp [r, a, constantCoeff_translate, mul_inv_cancel₀ hx]
  let g := (C a * ∑ i ∈ Finset.range (J+1), r^i) * monomial m.val (1 : K)
  let P (i : σ →₀ ℕ) := i.degree ≤ J
  refine ⟨translate (-x) (keep P g), (totalDegree_translate_le ..).trans ?_, ?_⟩
  · exact Finset.sup_le fun i hi => (mem_support_keep.mp hi).2
  intro k
  rw [map_mul, translate_translate, add_neg_cancel, translate_zero, AlgHom.id_apply,
    coeff_mul_trunc]
  unfold g
  rw [← mul_assoc, ← mul_assoc, show translate x f * C a = 1 - r by rw [sub_sub_cancel],
    mul_neg_geom_sum, sub_mul, one_mul, coeff_sub_apply, coeff_pow_vanish hr _ k, sub_zero]

/-- Every target can be separated by a polynomial of bounded cost. -/
def Separated (x : Λ → σ → K) (v : σ → ℝ) (b : ℝ) : Prop :=
  ∀ l, ∃ Q : MvPolynomial σ K, Deg v b Q ∧ eval (x l) Q ≠ 0 ∧
    ∀ l', l' ≠ l → eval (x l') Q = 0

/-- Arbitrary grids, including grids recovered after a change of axes. -/
theorem separated_grid {A : Type*} [Fintype A] {x : Λ → σ → K}
    (L : A → MvPolynomial σ K) (D : A → Finset K) (c : A → ℝ)
    (hc : ∀ a, 0 ≤ c a) (hL : ∀ a, Deg v (c a) (L a))
    (hD : ∀ a l, eval (x l) (L a) ∈ D a)
    (hi : Function.Injective (fun l a => eval (x l) (L a))) :
    Separated x v (∑ a, (D a).card * c a) := by
  classical
  intro l
  let E (a : A) := (D a).erase (eval (x l) (L a))
  let Q (a : A) := ∏ u ∈ E a, (L a - C u)
  refine ⟨∏ a, Q a, ?_, ?_, ?_⟩
  · refine Deg.prod fun a _ => ?_
    refine (Deg.prod (d := fun _ => c a) (fun u (_ : u ∈ E a) =>
      (hL a).sub (Deg.C (r := u) (hc a)))).mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.erase_subset ..))) (hc a)
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    unfold Q
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
    rw [map_sub, eval_C]
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hu).1.symm
  · intro l' hl'
    have hne := mt (@hi l' l) hl'
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    unfold Q
    rw [map_prod]
    have hu : eval (x l') (L a) ∈ E a := Finset.mem_erase.mpr ⟨ha, hD _ _⟩
    refine Finset.prod_eq_zero hu ?_
    rw [map_sub, eval_C, sub_self]

theorem Separated.mono {x : Λ → σ → K} {a b : ℝ} (h : Separated x v a) (h' : a ≤ b) :
    Separated x v b := by
  intro l
  obtain ⟨Q, hQ, hu, hv⟩ := h l
  exact ⟨Q, hQ.mono h', hu, hv⟩

def selectorCost (b : ℝ) (J : ℕ) : ℝ := (J+1 : ℝ)*b + J

/-- Interpolate a single Taylor coefficient on the entire grid. Its order
is J or less, and all the other specified coefficients vanish. -/
theorem Separated.select [DecidableEq Λ] [DecidableEq σ]
    {x : Λ → σ → K} {b : ℝ} (h : Separated x v b)
    (hv : ∀ i, v i ≤ 1) (l : Λ) (m : Mon σ J)
    {f : MvPolynomial σ K} (hf : eval (x l) f ≠ 0) :
    ∃ V : MvPolynomial σ K, Deg v (selectorCost b J) V ∧
      ∀ l' (k : Mon σ J), coeff k.val (translate (x l') (f * V)) =
        if (l, m) = (l', k) then 1 else 0 := by
  classical
  obtain ⟨Q, hQ, hn, ho⟩ := h l
  have hq : eval (x l) (f * Q ^ (J+1)) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero hf (pow_ne_zero _ hn)
  obtain ⟨P, hP, hc⟩ := local_selector hq m
  refine ⟨Q^(J+1)*P, ?_, ?_⟩
  · have hd : Deg v (J : ℝ) P :=
      ((Deg.total P).mono (Nat.cast_le.mpr hP)).mono_weight hv
    exact ((hQ.pow _).mul hd).mono (by simp [selectorCost])
  intro l' k
  by_cases hl' : l' = l
  · subst l'
    rw [← mul_assoc, hc k, coeff_monomial_apply]
    simp only [Prod.mk.injEq, true_and, Mon.val_injective.eq_iff]
  · rw [mul_left_comm, map_mul, map_pow, coeff_pow_vanish
      (by rw [constantCoeff_translate]; exact ho l' hl') _ k, ite_eq_right]
    exact fun he => hl' (congrArg Prod.fst he.symm)

end Consecutive.Decode
