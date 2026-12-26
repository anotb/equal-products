module

public import Runs.DetectDrop

/-!
# A leading coefficient detector on any set of distinct shifts

For r shifts vᵢ use the Lagrange weights wᵢ. The detecting polynomial for i
is wᵢ times the Euclidean quotient of t·(X+vᵢ)^(r−1) by (X+vᵢ)^m.
Consequently the top r moments are controlled by the usual Lagrange formula.
The descending lemma from DetectDrop bounds all the others.

This works also for m < r and over finite fields, and the same multipliers
work for every polynomial of the prescribed degree.
-/

public section

namespace Consecutive.Detect

open Finset Polynomial

variable {ι F : Type*} [Field F] [DecidableEq ι]

/-- Lagrange weights projecting to the leading term on a shifted grid. -/
@[expose] noncomputable def weight (s : Finset ι) (v : ι → F) (i : ι) : F :=
  (∏ j ∈ s.erase i, (v i - v j))⁻¹

variable {s : Finset ι} {v : ι → F}

theorem weight_moment (hv : Set.InjOn v s) {a : ℕ} (ha : a < #s) :
    (∑ i ∈ s, weight s v i * (v i) ^ a) = if #s - 1 = a then 1 else 0 := by
  have hdeg : (X ^ a : F[X]).degree < ↑(#s) := by rw [degree_X_pow]; exact_mod_cast ha
  rw [← coeff_X_pow a (#s - 1) (R := F), Lagrange.coeff_eq_sum hv hdeg]
  exact sum_congr rfl fun i _ => by simp [weight, div_eq_mul_inv, mul_comm]

theorem weight_shifted_moment (hv : Set.InjOn v s) {a : ℕ} (ha : a < #s) :
    (∑ i ∈ s, C (weight s v i) * (X + C (v i)) ^ a) = if #s - 1 = a then 1 else 0 := by
  simp_rw [add_pow, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      ← map_pow, ← map_mul, ← map_sum, weight_moment hv ha]
    split <;> simp
  · intro k hk hk0
    have hk' := mem_range.mp hk
    have he : #s - 1 ≠ a - k := by omega
    simp_rw [← mul_assoc, mul_comm (C (weight s v _)) (X^k), mul_assoc (X^k) (C _) (C _ ^ _),
      ← map_pow, ← map_mul]
    rw [← sum_mul, ← mul_sum, ← map_sum, weight_moment hv (by omega), ite_eq_right he]
    simp

/-- Polynomial part of t·(X+v)^(r−1−m). -/
@[expose] noncomputable def regular (t : F[X]) (r m : ℕ) (v : F) : F[X] :=
  (t * (X + C v) ^ (r - 1)) /ₘ (X + C v) ^ m

theorem regular_bound (t : F[X]) (r m : ℕ) (v : F) :
    (regular t r m v).natDegree ≤ t.natDegree + (r - 1) - m := by
  rw [regular, natDegree_divByMonic _ ((monic_X_add_C v).pow _),
    natDegree_pow, natDegree_X_add_C, mul_one]
  apply Nat.sub_le_sub_right
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_X_add_C, mul_one]

/-- Only the high moments are needed from the Euclidean division. -/
theorem regular_error (t : F[X]) (v : F) {r m b : ℕ} (hb : b ≤ m) (hr : m < b + r) :
    (regular t r m v * (X + C v) ^ b - t * (X + C v) ^ (r - 1 - (m - b))).natDegree ≤ m := by
  let z := X + C v
  let err := regular t r m v * z ^ b - t * z ^ (r - 1 - (m - b))
  change err.natDegree ≤ m
  have hz : z ≠ 0 := X_add_C_ne_zero v
  have hd : (z ^ m).natDegree = m := by rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have hre : err * z ^ (m-b) = -((t * z ^ (r-1)) %ₘ z ^ m) := by
    dsimp only [err]
    rw [sub_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
      Nat.add_sub_of_le hb, Nat.sub_add_cancel (by omega : m-b ≤ r-1)]
    rw [mul_comm (regular t r m v)]
    have h := modByMonic_add_div (t * z ^ (r-1)) (z ^ m)
    change z ^ m * ((t * z ^ (r-1)) /ₘ z^m) - _ = _
    nth_rw 2 [← h]
    ring
  by_cases he : err = 0
  · simp [he]
  apply le_trans (natDegree_le_of_dvd (dvd_mul_right _ (z ^ (m-b))) (mul_ne_zero he (pow_ne_zero _ hz)))
  rw [hre, natDegree_neg]
  exact (natDegree_modByMonic_le _ ((monic_X_add_C v).pow m)).trans_eq hd

/-- The multiplier assigned to a shift. -/
@[expose] noncomputable def multiplier (s : Finset ι) (v : ι → F) (t : F[X]) (m : ℕ) (i : ι) : F[X] :=
  C (weight s v i) * regular t #s m (v i)

theorem multiplier_bound (s : Finset ι) (v : ι → F) (t : F[X]) (m : ℕ) (i : ι) :
    (multiplier s v t m i).natDegree ≤ t.natDegree + (#s - 1) - m :=
  (natDegree_C_mul_le _ _).trans (regular_bound _ _ _ _)

theorem multiplier_moment (hv : Set.InjOn v s) (t : F[X]) {m b : ℕ} (hb : b ≤ m)
    (hband : m < b + #s) :
    (moment s v (multiplier s v t m) b - if b = m then t else 0).natDegree ≤ m := by
  let a := #s - 1 - (m-b)
  have ha : a < #s := by dsimp [a]; omega
  have hiff : #s-1 = a ↔ b = m := by dsimp [a]; omega
  have hsum : (∑ i ∈ s, C (weight s v i) * (t * (X + C (v i)) ^ a)) =
      if b = m then t else 0 := by
    simp_rw [mul_left_comm (C _) t]
    rw [← mul_sum, weight_shifted_moment hv ha]
    simp only [hiff]
    split <;> simp
  rw [← hsum, moment, ← sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [multiplier, mul_assoc, ← mul_sub]
  exact (natDegree_C_mul_le _ _).trans (regular_error t (v i) hb hband)

omit [DecidableEq ι] in
/-- Applying any weighted sum of translates to a polynomial is a sum of
its coefficients against the shifted moments. -/
theorem shift_expand (s : Finset ι) (v : ι → F) (u : ι → F[X]) (Q : F[X]) {m : ℕ}
    (hm : Q.natDegree = m) :
    ∑ i ∈ s, u i * taylor (v i) Q =
      ∑ b ∈ range (m+1), C (Q.coeff b) * moment s v u b := by
  have he : Q = ∑ b ∈ range (m+1), C (Q.coeff b) * X ^ b := by
    rw [← hm, ← Q.as_sum_range_C_mul_X_pow]
  nth_rw 1 [he]
  simp_rw [map_sum, taylor_mul, taylor_C, taylor_X_pow, mul_sum, moment, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

/-- Degree bound for extracting an arbitrary leading coefficient. -/
theorem extract (hv : Set.InjOn v s) (hs : 0 < #s) {n m : ℕ} (hmn : m + #s ≤ n)
    {t : F[X]} (ht : t.natDegree ≤ n) {Q : F[X]} (hQ : Q.natDegree = m) :
    ((∑ i ∈ s, multiplier s v t m i * taylor (v i) Q) -
      C Q.leadingCoeff * t).natDegree ≤ n - #s := by
  let u := multiplier s v t m
  have hmt : (moment s v u m - t).natDegree ≤ m := by
    simpa [u] using multiplier_moment hv t (le_refl m) (by omega)
  have ht0 : (moment s v u m).natDegree ≤ n - #s + #s := by
    have hn := natDegree_add_le_of_degree_le (hmt.trans (by omega : m ≤ n)) ht
    rwa [sub_add_cancel, ← Nat.sub_add_cancel (by omega : #s ≤ n)] at hn
  have hlow : ∀ b < m, (moment s v u b).natDegree ≤ n - #s := by
    apply moment_lower s v u ht0
    intro b hb h
    have hh := multiplier_moment hv t hb.le h
    simp only [ite_eq_right hb.ne, sub_zero] at hh
    exact hh.trans (by omega)
  rw [shift_expand s v u Q hQ, sum_range_succ, ← hQ, ← leadingCoeff, add_sub_assoc, ← mul_sub, hQ]
  refine natDegree_add_le_of_degree_le ?_ ((natDegree_C_mul_le _ _).trans (hmt.trans (by omega : m ≤ n - #s)))
  exact natDegree_sum_le_of_forall_le _ _ fun b hb =>
    (natDegree_C_mul_le _ _).trans (hlow b (mem_range.mp hb))

/-- Uniform in Q, with no restriction on characteristic beyond distinctness
of the r shifts. -/
theorem laurent {n m r : ℕ} (hr : 0 < r) (hmn : m + r ≤ n)
    {t : F[X]} (ht : t.natDegree ≤ n)
    (hinj : Function.Injective (fun i : Fin r => (i.val : F))) :
    ∃ u : Fin r → F[X], (∀ i, (u i).natDegree ≤ n + r) ∧
      ∀ Q : F[X], Q.Monic → Q.natDegree = m →
        ((∑ i, u i * taylor (i.val : F) Q) - t).natDegree ≤ n - r := by
  let v := fun i : Fin r => (i.val : F)
  refine ⟨multiplier univ v t m, ?_, ?_⟩
  · intro i
    apply (multiplier_bound ..).trans
    rw [card_univ, Fintype.card_fin]
    omega
  · intro Q hm hq
    have hs : 0 < #(univ : Finset (Fin r)) := by simpa using hr
    simpa [v, hm.leadingCoeff] using
      extract (s := univ) hinj.injOn hs (by simpa using hmn) ht hq

end Consecutive.Detect
