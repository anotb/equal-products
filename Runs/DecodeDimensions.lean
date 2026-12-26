module

public import Runs.DecodeBudget

/-!
# Weighted dimension count

Division of each exponent by its own integer step sends a row monomial to
one ordinary order and its vector of remainders. The product of step sizes
accounts for the target grid and a constant independent of the lengths.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)

variable {σ : Type*} [Fintype σ] {v : σ → ℝ} {L S : ℝ} {a : σ → ℕ}
  {J T j : ℕ} {Γ g c b ρ : ℝ}

theorem quotient_degree {m : σ →₀ ℕ} (ha : ∀ i, S ≤ a i * v i)
    (hv : ∀ i, 0 < v i) (hm : weight v m ≤ L) (hS : 0 < S) (h : L < (j+1 : ℝ)*S) :
    (Finsupp.equivFunOnFinite.symm (fun i => m i / a i)).degree ≤ j := by
  have eq (i : σ) : ((m i / a i : ℕ) : ℝ) * S ≤ m i * v i := by
    calc
      _ ≤ ↑(m i / a i : ℕ) * (a i * v i) :=
        mul_le_mul_of_nonneg_left (ha i) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [mul_comm]; exact Nat.mul_div_le _ _)) (hv i).le
  have le : (∑ i, ((m i / a i : ℕ) : ℝ))*S ≤ weight v m := by
    rw [Finset.sum_mul, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_le_sum fun i _ => (eq i).trans_eq (nsmul_eq_mul _ _).symm
  have lt := (mul_lt_mul_iff_left₀ hS).mp (lt_of_le_of_lt (le.trans hm) h)
  rw [Finsupp.degree_eq_sum]
  apply Nat.le_of_lt_succ
  exact_mod_cast lt

theorem card_block (hv : ∀ i, 0 < v i)
    (ha : ∀ i, S ≤ a i * v i) (hS : 0 < S) (h : L < (j+1 : ℝ)*S) :
    card ↥(rowset hv L) ≤ (∏ i, a i) * card (Mon σ j) := by
  classical
  have ha' (i : σ) : 0 < a i := Nat.pos_of_ne_zero fun hi => by
    have := ha i
    rw [hi, Nat.cast_zero, zero_mul] at this
    exact hS.not_ge this
  let split (m : ↥(rowset hv L)) : (∀ i, Fin (a i)) × Mon σ j :=
    ⟨fun i => ⟨m.val i % a i, Nat.mod_lt _ (ha' i)⟩,
      ⟨_, quotient_degree ha hv ((mem_rowset hv).mp m.property) hS h⟩⟩
  have hinj : Function.Injective split := by
    intro m n e
    apply Subtype.ext
    ext i
    have er : m.val i % a i = n.val i % a i :=
      congrArg Fin.val (congrFun (congrArg Prod.fst e) i)
    have eq : m.val i / a i = n.val i / a i :=
      DFunLike.congr_fun (congrArg (fun x => x.2.val) e) i
    exact (Nat.mod_add_div (m.val i) (a i)).symm.trans
      (by rw [eq, er, Nat.mod_add_div])
  simpa only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective split hinj

theorem Plan.dimension_block (plan : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (ha : ∀ i, 2*(c+2)/ρ ≤ a i * v i)
    (T : ℕ) (e : Bool) :
    card ↥(sets hv Γ g c T e) ≤ (∏ i, a i) * card (Mon σ (⌊ρ*T⌋₊ / 2)) := by
  have hr := plan.rho_pos
  have hc := plan.cost_nn
  refine card_block hv ha (by positivity) ((plan.budget_le hΓ T e).trans_lt ?_)
  rw [← mul_div_assoc, lt_div_iff₀ hr]
  have he : ⌊ρ*T⌋₊ + 1 ≤ 2*(⌊ρ*T⌋₊ / 2 + 1) := by omega
  have he' : (⌊ρ*T⌋₊ : ℝ) + 1 ≤ 2*((⌊ρ*T⌋₊ / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast he
  have lt := lt_of_lt_of_le (Nat.lt_floor_add_one (ρ*T)) he'
  linear_combination (c+2)*lt

theorem Plan.dimension (plan : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (ha : ∀ i, 2*(c+2)/ρ ≤ a i * v i) (T : ℕ) :
    card (Row (sets hv Γ g c T)) ≤ 2*(∏ i, a i) * card (Mon σ (⌊ρ*T⌋₊ / 2)) := by
  rw [Fintype.card_sigma, Fintype.sum_bool, mul_assoc, two_mul]
  exact Nat.add_le_add (plan.dimension_block hΓ hv ha T true)
    (plan.dimension_block hΓ hv ha T false)

/-- If the separation cost is uniformly bounded below in each axis,
the ratio of the row count to the number of target columns stays bounded. -/
theorem Plan.uniform_dimension (plan : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) {N : ℕ} {n : σ → ℕ} (hn : ∏ i, n i = N)
    {w : ℝ} (hw : 0 < w) (hmin : ∀ i, w ≤ n i * v i)
    (T : ℕ) :
    card (Row (sets hv Γ g c T)) ≤
      (2*⌈(2*(c+2)/ρ)/w⌉₊^card σ) * (N * card (Mon σ (⌊ρ*T⌋₊ / 2))) := by
  let A := ⌈(2*(c+2)/ρ)/w⌉₊
  have ha : ∀ i, 2*(c+2)/ρ ≤ (↑(A*n i) : ℝ) * v i := by
    intro i
    rw [Nat.cast_mul, mul_assoc]
    exact ((div_le_iff₀ hw).mp (Nat.le_ceil _)).trans
      (mul_le_mul_of_nonneg_left (hmin i) (Nat.cast_nonneg _))
  refine (plan.dimension hΓ hv ha T).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hn]
  simp only [A, mul_assoc]

theorem Plan.column_growth (plan : Plan Γ g c b ρ)
    (hT : 1 ≤ ρ*T) : card (Mon σ (⌊ρ*T⌋₊ / 2)) ≤ T ^ card σ := by
  obtain ⟨_,ht,_,_⟩ := plan.sizes hT rfl
  exact (Mon.card_le ..).trans (Nat.pow_le_pow_left (by omega) _)

theorem Plan.polynomial_growth (plan : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) {N : ℕ} {n : σ → ℕ} (hn : ∏ i, n i = N)
    {w : ℝ} (hw : 0 < w) (hmin : ∀ i, w ≤ n i * v i)
    (hT : 1 ≤ ρ*T) (hc : 2*⌈(2*(c+2)/ρ)/w⌉₊^card σ ≤ T)
    {r : ℕ} (hN : N ≤ T^r) :
    card (Row (sets hv Γ g c T)) ≤ T^(1 + (r + card σ)) := by
  rw [pow_add, pow_add, pow_one]
  exact (plan.uniform_dimension hΓ hv hn hw hmin T).trans
    (Nat.mul_le_mul hc (Nat.mul_le_mul hN (plan.column_growth hT)))

end Consecutive.Decode
