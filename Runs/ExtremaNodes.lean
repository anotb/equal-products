module

public import Runs.ExtremaBasic
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

/-- Ratios between the extreme values are independent of the scale. -/
theorem scale (a k : ℕ) (x : ℝ) : aeval x (poly a k) = (a : ℝ) * aeval x (poly 1 k) := by
  simp [aeval_poly_real]

theorem eval_end (a : ℕ) (hi : i ∈ Icc 1 k) : aeval (-(i:ℝ)) (poly a k) = 0 := by
  rw [aeval_poly_real, prod_eq_zero hi (by simp), mul_zero]

theorem eval_gap (ha : 0 < a) (k i : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(i:ℝ)-1) (-i)) : aeval x (poly a k) ≠ 0 := by
  rw [aeval_poly_real]
  refine mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr ?_)
  intro j _
  rcases le_or_gt j i with hj | hj
  · have : (j:ℝ) ≤ i := by exact_mod_cast hj
    exact ne_of_lt (by linarith [hx.2])
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast hj
    exact ne_of_gt (by linarith [hx.1])

def Peak (k i : ℕ) (x : ℝ) : Prop :=
  x ∈ Set.Ioo (-(i:ℝ) - 1) (-i) ∧
  IsMaxOn (fun y : ℝ => |aeval y (poly 1 k)|) (Set.Icc (-(i:ℝ)-1) (-i)) x

theorem peak_exists (hi : i ∈ Ico 1 k) : ∃ x : ℝ, Peak k i x := by
  rw [mem_Ico] at hi
  let f : ℝ → ℝ := fun y => |aeval y (poly 1 k)|
  have hf : Continuous f := (poly 1 k).differentiable_aeval.continuous.abs
  have he₁ : f (-(i:ℝ)-1) = 0 := by
    rw [show -(i:ℝ)-1 = -((i+1:ℕ):ℝ) by push_cast; ring]
    exact (congrArg abs <| eval_end 1 (mem_Icc.mpr (by omega : 1 ≤ i+1 ∧ i+1 ≤ k))).trans abs_zero
  have he₂ : f (-i) = 0 := by
    exact (congrArg abs <| eval_end 1 (mem_Icc.mpr (by omega : 1 ≤ i ∧ i ≤ k))).trans abs_zero
  let y : ℝ := -i-1/2
  have hy : y ∈ Set.Ioo (-(i:ℝ)-1) (-i) := by
    dsimp [y]; constructor <;> linarith
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-(i:ℝ)-1) (-i)).Nonempty from ⟨y, Set.Ioo_subset_Icc_self hy⟩)
    hf.continuousOn
  have hn : 0 < f x := (abs_pos.mpr (eval_gap (by decide : 0 < 1) k i hy)).trans_le
    (hm (Set.Ioo_subset_Icc_self hy))
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, hm⟩
  · rintro rfl
    exact hn.ne' he₁
  · rintro rfl
    exact hn.ne' he₂

/-- One peak in each open gap, with a dummy value off the index set. -/
def node (k i : ℕ) : ℝ := if h : i ∈ Ico 1 k then (peak_exists h).choose else 0

theorem peak_node (hi : i ∈ Ico 1 k) : Peak k i (node k i) := by
  rw [node, dite_eq_left hi]
  exact (peak_exists hi).choose_spec

theorem node_bounds (hi : i ∈ Ico 1 k) :
    -(i:ℝ) - 1 < node k i ∧ node k i < -i :=
  (peak_node hi).1

theorem peak_critical (ha : 0 < a) (hi : i ∈ Ico 1 k) {x : ℝ} (peak : Peak k i x) :
    x ∈ (poly a k).derivative.rootSet ℝ := by
  have he : (poly a k).derivative ≠ 0 := by
    rw [Ne, derivative_eq_zero, poly_natDegree ha]
    exact Nat.ne_of_gt (lt_trans (by decide : 0 < 1) ((mem_Ico.mp hi).1.trans_lt (mem_Ico.mp hi).2))
  rw [mem_rootSet_of_ne he, ← Polynomial.deriv_aeval]
  let I := Set.Icc (-(i:ℝ)-1) (-i)
  have hi' : I ∈ nhds (x) := Icc_mem_nhds peak.1.1 peak.1.2
  have h : IsMaxOn (fun y : ℝ => |aeval y (poly a k)|) I (x) := by
    intro y hy
    dsimp
    rw [scale a, scale a, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (peak.2 hy) (abs_nonneg _)
  rcases le_total 0 (aeval (x) (poly a k)) with hpos | hneg
  · have hm : IsMaxOn (fun y : ℝ => aeval y (poly a k)) I (x) := by
      intro y hy
      exact (le_abs_self _).trans ((h hy).trans_eq <| abs_of_nonneg hpos)
    exact (hm.isLocalMax hi').deriv_eq_zero
  · have hm : IsMinOn (fun y : ℝ => aeval y (poly a k)) I (x) := by
      intro y hy
      have := (neg_le_abs _).trans ((h hy).trans_eq <| abs_of_nonpos hneg)
      exact neg_le_neg_iff.mp this
    exact (hm.isLocalMin hi').deriv_eq_zero

theorem node_critical (ha : 0 < a) (hi : i ∈ Ico 1 k) :
    node k i ∈ (poly a k).derivative.rootSet ℝ  := peak_critical ha hi (peak_node hi)

theorem deriv_nonzero (ha : 0 < a) (hk : 0 < k) : (poly a k).derivative ≠ 0 := by
  rw [derivative_ne_zero, poly_natDegree ha]
  exact hk.ne'

theorem deriv_degree (ha : 0 < a) (k : ℕ) : (poly a k).derivative.natDegree = k - 1 := by
  rw [natDegree_derivative, poly_natDegree ha]

theorem node_gap_unique (hi : i ∈ Ico 1 k) {j : ℕ}
    (h : node k i ∈ Set.Ioo (-(j:ℝ)-1) (-j)) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · have : (i:ℝ)+1 ≤ j := by exact_mod_cast e
    linarith [(node_bounds hi).1, h.2]
  · exact e
  · have : (j:ℝ)+1 ≤ i := by exact_mod_cast e
    linarith [(node_bounds hi).2, h.1]

theorem node_injective (k : ℕ) : Set.InjOn (node k) ↑(Ico 1 k) := by
  intro i hi j hj e
  exact node_gap_unique hi (by rw [e]; exact (peak_node hj).1)

theorem critical_eq (ha : 0 < a) (k : ℕ) :
    (poly a k).derivative.rootSet ℝ = node k '' ↑(Ico 1 k) := by
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (rootSet_finite ..)
  · rintro x ⟨i, hi, rfl⟩
    exact node_critical ha hi
  · rw [(node_injective k).ncard_image, Set.ncard_coe_finset, Nat.card_Ico, ← deriv_degree ha]
    exact ncard_rootSet_le ..

theorem critical_card (ha : 0 < a) (k : ℕ) :
    ((poly a k).derivative.rootSet ℝ).ncard = k - 1 := by
  rw [critical_eq ha, (node_injective k).ncard_image, Set.ncard_coe_finset, Nat.card_Ico]

theorem critical_split (ha : 0 < a) (k : ℕ) :
    ((poly a k).derivative.map (algebraMap ℚ ℝ)).Splits := by
  refine splits_iff_card_roots.mpr (le_antisymm (card_roots' _) ?_)
  rw [natDegree_map, deriv_degree ha, ← critical_card ha, rootSet, Set.ncard_coe_finset]
  exact Multiset.toFinset_card_le _

theorem critical_sep (ha : 0 < a) (hk : 0 < k) : (poly a k).derivative.Separable := by
  refine (card_rootSet_eq_natDegree_iff_of_splits (deriv_nonzero ha hk)
    (critical_split ha k)).mp ?_
  rw [deriv_degree ha, ← critical_card ha]
  simp [Set.ncard]

theorem critical_unique (ha : 0 < a) {x : ℝ} (h : x ∈ (poly a k).derivative.rootSet ℝ)
    (hx : x ∈ Set.Ioo (-(j:ℝ)-1) (-j)) : x = node k j := by
  rw [critical_eq ha] at h
  obtain ⟨i, hi, rfl⟩ := h
  rw [node_gap_unique hi hx]

end Consecutive.Extrema

end
