module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# A Casoratian over a domain

The consecutive-row argument of OpenAI, OAI.NumberTheory.ABC.Zero.Wronskian
(Apache 2.0, revision 25d68c071b48) is adapted here to a ring automorphism.
Translation of polynomials then gives a bounded-shift elimination.
-/

@[expose] public section
namespace Consecutive.Elim

open Matrix Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If consecutive automorphism rows give a singular square matrix, then a
nonzero column vector annihilates *every* subsequent row. -/
theorem consecutive_kernel (σ : R ≃+* R) {n : ℕ} (v : ℕ → Fin n → R)
    (hv : ∀ i j, σ (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → R, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  -- Row k depends (over the fraction field) on rows i<k.
  let ann (x : Fin n → R) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → R) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz : y i = 0
      · rw [hz, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
    · simp
  have move (i : ℕ) (x : Fin n → R) :
      σ (v i ⬝ᵥ (σ.symm ∘ x)) = v (i + 1) ⬝ᵥ x := by
    simp [dotProduct, hv]
  have stable (x : Fin n → R) (h : ann x) : ann (σ.symm ∘ x) := by
    apply dep
    intro i hi
    apply σ.injective
    rw [move, h (i+1) hi, map_zero]
  have all (i : ℕ) (x : Fin n → R) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih => rw [← move, ih _ (stable x h), map_zero]
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩

/-- The matrix of the first n translates of n independent polynomials.
The row index counts translations, and the column index selects a polynomial. -/
noncomputable def casoratian {n : ℕ} (v : Fin n → R[X]) : Matrix (Fin n) (Fin n) R[X] :=
  Matrix.of fun i j => taylor (i.val : R) (v j)

/-- The Casoratian is nonsingular when the interpolation nodes up to the
degree bound are distinct. No bound on the sum of the degrees is required. -/
theorem casoratian_ne_zero {n D : ℕ} (v : Fin n → R[X]) (hli : LinearIndependent R v)
    (hdeg : ∀ j, (v j).natDegree ≤ D)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : R))) :
    (casoratian v).det ≠ 0 := by
  classical
  intro hz
  let w (i : ℕ) (j : Fin n) := taylor (i : R) (v j)
  have move (i : ℕ) (j : Fin n) : (taylorEquiv (1:R)).toRingEquiv (w i j) = w (i+1) j := by
    change taylor 1 (taylor (i : R) (v j)) = taylor ((↑(i+1 : ℕ)) : R) (v j)
    rw [taylor_taylor, Nat.cast_add, Nat.cast_one, add_comm]
  obtain ⟨x, hx, hall⟩ := consecutive_kernel _ w move hz
  have kill (a : ℕ) (j : Fin n) : (x j).coeff a = 0 := by
    induction a using Nat.strong_induction_on generalizing j with
    | h a ih =>
      let c (j : Fin n) := (x j).coeff a
      have low (i : ℕ) (j : Fin n) :
          (w i j * x j).coeff a = c j * (v j).eval (i:R) := by
        rw [coeff_mul, Finset.sum_eq_single (0, a)]
        · simp [w, taylor_coeff_zero, c, mul_comm]
        · rintro ⟨u, b⟩ hb hne
          simp only [Finset.mem_antidiagonal] at hb
          rw [ih b (by simp only [ne_eq, Prod.mk.injEq] at hne; omega), mul_zero]
        · simp
      apply Fintype.linearIndependent_iff.mp hli c _ j
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hchar
      · intro i
        rw [eval_finsetSum]
        have h := congrArg (fun P : R[X] => P.coeff a) (hall i.val)
        simpa only [dotProduct, finsetSum_coeff, low, coeff_zero, eval_smul, smul_eq_mul] using h
      · rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _
          (fun j _ => (natDegree_smul_le _ _).trans (hdeg j)))
  apply hx
  funext j
  ext a
  exact (kill a j).trans (coeff_zero a).symm

end Consecutive.Elim
