module

public import Runs.ExtremaSymmetry

@[expose] public section

noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

/-- Critical values of a selected factor of the derivative. -/
def values (g B : ℚ[X]) : Set ℝ := (fun u : ℝ => aeval u g) '' (B.rootSet ℝ)

theorem values_finite (g B : ℚ[X]) : (values g B).Finite :=
  (B.rootSet_finite ℝ).image _

theorem values_le (g B : ℚ[X]) : (values g B).ncard ≤ B.natDegree :=
  (Set.ncard_image_le (B.rootSet_finite ℝ)).trans (B.ncard_rootSet_le ℝ)

def hits (a k : ℕ) (S : Set ℝ) : Set ℕ :=
  {i ∈ (↑(Ico 1 k) : Set ℕ) | value a k i ∈ S}

theorem hits_bound (ha : 0 < a) (k : ℕ) (g B : ℚ[X]) :
    k-1 ≤ (unmatched (poly a k) g B).ncard + (hits a k (values g B)).ncard := by
  let H := hits a k (values g B)
  have hs : H ⊆ (↑(Ico 1 k) : Set ℕ) := fun _ hi => hi.1
  have hc := Set.ncard_sdiff_add_ncard_of_subset hs
  rw [Set.ncard_coe_finset, Nat.card_Ico] at hc
  rw [← hc]
  apply Nat.add_le_add_right
  have hi := (node_injective k).mono (Set.sdiff_subset (t := H))
  rw [← hi.ncard_image]
  refine Set.ncard_le_ncard ?_ ((rootSet_finite ..).sep _)
  rintro _ ⟨i, ⟨him, him'⟩, rfl⟩
  exact ⟨node_critical ha him, fun v hv e => him' ⟨him, v, hv, e.symm⟩⟩

theorem hits_le_odd (ha : 0 < a) (ho : k % 2 = 1) {S : Set ℝ} (hs : S.Finite) :
    (hits a k S).ncard ≤ S.ncard := by
  have h : Set.InjOn (value a k) (hits a k S) :=
    (odd_injective ha ho).mono (fun _ hi => hi.1)
  rw [← h.ncard_image]
  exact Set.ncard_le_ncard (by rintro _ ⟨i, hi, rfl⟩; exact hi.2) hs

theorem hits_le_twice (ha : 0 < a) (k : ℕ) {S : Set ℝ} (hs : S.Finite) :
    (hits a k S).ncard ≤ 2 * S.ncard := by
  let mark : ℕ → Bool × ℝ := fun i => (decide (2*i ≤ k), value a k i)
  have hi : Set.InjOn mark (hits a k S) := by
    intro i hi j hj e
    simp [mark] at e
    have h₁ : i ∈ Ico 1 k := hi.1
    have h₂ : j ∈ Ico 1 k := hj.1
    have h := abs_equal ha h₁ h₂ (congrArg abs e.2)
    rw [mem_Ico] at h₁ h₂
    omega
  have hs' : mark '' hits a k S ⊆ Set.univ ×ˢ S := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨Set.mem_univ _, hi.2⟩
  rw [← hi.ncard_image]
  refine (Set.ncard_le_ncard hs' (Set.finite_univ.prod hs)).trans ?_
  rw [Set.ncard_prod, Set.ncard_univ]
  simp

theorem values_odd_avoid (a : ℕ) (ho : k % 2 = 1) (hb : 0 < b)
    (he : l % 2 = 0) :
    (hits a k (values (poly b l) (poly b l).derivative)).ncard ≤ k/2 := by
  let H := hits a k (values (poly b l) (poly b l).derivative)
  have hv : ∀ i ∈ H, ∃ j ∈ Ico 1 l, value b l j = value a k i := by
    rintro i ⟨_, v, hv, h⟩
    rw [critical_eq hb l] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact ⟨j, hj, h⟩
  have hi : Set.InjOn (fold k) H := by
    intro i hi j hj e
    have h₁ : i ∈ Ico 1 k := hi.1
    have h₂ : j ∈ Ico 1 k := hj.1
    have h : i = j ∨ i = k-j := by
      rw [mem_Ico] at h₁ h₂
      unfold fold at e
      omega
    rcases h with h | h
    · exact h
    obtain ⟨u, hu, eu⟩ := hv i hi
    obtain ⟨v, hv', ev⟩ := hv j hj
    exact False.elim (even_no_opposite hb he hu hv'
      (by rw [eu, ev, h, odd_reflect a ho h₂]))
  have hs : fold k '' H ⊆ (↑(Icc 1 (k/2)) : Set ℕ) := by
    rintro _ ⟨i, hi, rfl⟩
    exact fold_mem hi.1
  rw [← hi.ncard_image]
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [Set.ncard_coe_finset, Nat.card_Icc]
  omega

theorem values_even_le (hb : 0 < b) (he : l % 2 = 0) :
    (values (poly b l) (poly b l).derivative).ncard ≤ l/2 := by
  have hs : values (poly b l) (poly b l).derivative ⊆
      value b l '' (↑(Icc 1 (l/2)) : Set ℕ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [critical_eq hb] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    refine ⟨fold l j, fold_mem hj, ?_⟩
    change value b l (fold l j) = value b l j
    rcases le_total j (l-j) with h | h
    · rw [fold, min_eq_left h]
    · rw [fold, min_eq_right h, even_reflect b he hj]
  refine (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Finset.finite_toSet _)).trans ?_)
  rw [Set.ncard_coe_finset, Nat.card_Icc]
  omega

theorem equal_length_two (hb : 0 < b) (hab : b < a) (hk : 3 ≤ k) :
    2 ≤ (unmatched (poly a k) (poly b k) (poly b k).derivative).ncard := by
  have h₁ : 1 ∈ Ico 1 k := mem_Ico.mpr (by omega)
  have h₂ := reflected_index h₁
  have hn : node k 1 ≠ node k (k-1) := fun e => by
    have := node_injective k h₁ h₂ e
    omega
  have hw : |value b k 1| < |value a k 1| := by
    rw [value_scale b, value_scale a, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (b:ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (a:ℝ) by positivity)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hab)
      (abs_pos.mpr (value_ne (by decide : 0 < 1) h₁))
  have hu : ∀ i ∈ Ico 1 k, |value a k i| = |value a k 1| →
      node k i ∈ unmatched (poly a k) (poly b k) (poly b k).derivative := by
    intro i hi e
    refine ⟨node_critical (hb.trans hab) hi, fun v hv he => ?_⟩
    rw [critical_eq hb] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have h : value a k i = value b k j := he
    exact (hw.trans_le e.ge).not_ge (h ▸ max_abs hb hj)
  have hs : {node k 1, node k (k-1)} ⊆
      unmatched (poly a k) (poly b k) (poly b k).derivative := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hu 1 h₁ rfl
    · rw [Set.mem_singleton_iff.mp hx]
      exact hu _ h₂ (abs_reflect a h₁)
  rw [← Set.ncard_pair hn]
  exact Set.ncard_le_ncard hs ((rootSet_finite ..).sep _)

end Consecutive.Extrema

end
