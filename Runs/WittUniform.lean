module

public import Runs.WittFixedSystem

/-!
# The uniform Witt-grid construction

For one fixed length, the second base degree stays bounded and the
polynomial degree in the second Witt vector is at most 1.20 A P.
For two moving lengths, both relative degrees can be made as small
as prescribed. In both constructions the polynomial, projections and
contacts have common constants chosen before the prime.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid
open MvPolynomial OAI.NumberTheory.ABC.Witt

theorem cap_positive (m a : ℕ) (h : 0 < a) : 0 < Projection.cap m a := by
  unfold Projection.cap Projection.constant
  exact Nat.mul_pos (Nat.succ_pos _) (h.trans_le (Projection.le_limit ..))

/-- The fixed-length Witt proposition, including the projection and all local contacts. -/
theorem fixed_packet_large {l : ℕ} (hl : 0 < l) :
    ∃ m A b C W₀ a : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧ 0 < a ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k : ℕ}, 51 ≤ k →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
       20*k < p → l < p → a < p →
       ∃ (f : WP Bool (m+1) K) (B : MvPolynomial Bool K),
         Packet p b C W₀ (k*a) a a (0.03*k*A) (1.20*A) (outer k) (positive l) f B := by
  obtain ⟨m,A,b,C,hm,hA,hb,hC,hloss,h⟩ := fixed_grid_large l
  let c := C+2*A
  let a := Projection.cap m c
  have ha : 0 < a := cap_positive _ _ (by unfold c; omega)
  refine ⟨m,A,b,C,CRT.bound m b C,a,hm,hA,hb,hC,ha,hloss,?_⟩
  intro k hk p _ K _ _ _ hp hpl hpa
  have hi : Fintype.card (↥(outer k) × ↥(positive l)) ≤ 21*k*l := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, positive_card]
    exact Nat.mul_le_mul_right _ (outer_le (by omega))
  obtain ⟨f,hf⟩ := h hk hi (marks p m K (outer k) (positive l))
  have hX : 0.03*k*A ≤ k*(c:ℝ) := by
    have hC' : (0:ℝ) ≤ k*(C:ℝ) := by positivity
    have hA' : (0:ℝ) ≤ k*(A:ℝ) := by positivity
    unfold c
    push_cast
    linarith only [hC',hA']
  have hY : 1.20*A ≤ (1:ℕ)*(c:ℝ) := by
    unfold c
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) C, Nat.cast_nonneg (α:=ℝ) A]
  obtain ⟨B,hB⟩ := hf.packet (outer_nonempty k) (positive_nonempty hl)
    (outer_inj hp) (positive_inj hpl) (by positivity) (by positivity)
    (show C ≤ c by unfold c; omega) hX hY hpa
  rw [one_mul] at hB
  exact ⟨f,B,hB⟩

/-- The small relative degree construction for arbitrary length ratios. -/
theorem moving_packet_large {δ : ℝ} (hδ : 0 < δ) :
    ∃ m A b C W₀ a k₀ : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 2*b = A ∧ 0 < C ∧ 0 < a ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧ 0 < k₀ ∧
      ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
       20*k < p → 20*l < p → a < p →
       ∃ (f : WP Bool (m+1) K) (B : MvPolynomial Bool K),
         Packet p b C W₀ (k*a) (l*a) a (δ*k*A) (δ*l*A) (outer k) (outer l) f B := by
  obtain ⟨m,A,b,C,k₀,hm,hA,hb,hC,hloss,h⟩ := growing_grid_large 21 hδ
  obtain ⟨u,hu⟩ := exists_nat_gt (δ*A)
  let c := C+u
  let a := Projection.cap m c
  have ha : 0 < a := cap_positive _ _ (by unfold c; omega)
  refine ⟨m,A,b,C,CRT.bound m b C,a,k₀+1,hm,hA,hb,hC,ha,hloss,Nat.succ_pos _,?_⟩
  intro k l hk hl p _ K _ _ _ hp hpl hpa
  have hi : Fintype.card (↥(outer k) × ↥(outer l)) ≤ (21*k)*(21*l) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    exact Nat.mul_le_mul (outer_le (by omega)) (outer_le (by omega))
  obtain ⟨f,hf⟩ := h (by omega : k₀ ≤ k) (by omega : k₀ ≤ l) hi
    (marks p m K (outer k) (outer l))
  have hside (j : ℕ) : δ*j*A ≤ j*(c:ℝ) := by
    rw [mul_comm δ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..)))
      (Nat.cast_nonneg _)
  obtain ⟨B,hB⟩ := hf.packet (outer_nonempty k) (outer_nonempty l)
    (outer_inj hp) (outer_inj hpl) (by positivity) (by positivity)
    (show C ≤ c by unfold c; omega) (hside k) (hside l) hpa
  exact ⟨f,B,hB⟩

/-- The fixed-length detector with the unit-cleared contacts, energy
and degree estimates, and the complete signed range of shifts.
The certificate prime threshold is explicit once k is fixed. -/
theorem fixed_detector_large {l : ℕ} (hl : 0 < l) :
    ∃ m A b C W₀ a : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧ 0 < a ∧
      ∀ {k : ℕ}, 51 ≤ k → ∀ hz : a ≤ k,
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
        20*k < p → l < p → k*a < p →
        ∀ {n : ℕ}, (a+1)*(k*a)+k ≤ n →
        ∀ (t : Polynomial K), t.natDegree ≤ n →
        ∀ (κ : Bool → W p (m+1) K),
        ∃ S : Indices m, ∃ g L R V,
          FixedSystem b C W₀ (k*a) a n l (0.03*k*A) (1.20*A) hz κ t S g L R V := by
  obtain ⟨m,A,b,C,W₀,a,hm,hA,hb,hC,ha,_,h⟩ := fixed_packet_large hl
  refine ⟨m,A,b,C,W₀,a,hm,hA,hb,hC,ha,?_⟩
  intro k hk hz p _ K _ _ _ hp hpl hka n hn t ht κ
  obtain ⟨f,B,hB⟩ := h (K:=K) hk hp hpl (by omega)
  exact hB.fixed_system hka (by omega) (by omega) hz hn t ht κ

theorem fixed_packet {l : ℕ} (hl : 0 < l) :
    ∃ m A b C W₀ a : ℕ, 0 < m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧ 0 < a ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k : ℕ}, 51 ≤ k →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
       20*k < p → l < p → a < p →
       ∃ (f : WP Bool (m+1) K) (B : MvPolynomial Bool K),
         Packet p b C W₀ (k*a) a a (0.03*k*A) (1.20*A) (outer k) (positive l) f B := by
  obtain ⟨m,A,b,C,W₀,a,hm,h⟩ := fixed_packet_large hl
  exact ⟨m,A,b,C,W₀,a,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

theorem moving_packet {δ : ℝ} (hδ : 0 < δ) :
    ∃ m A b C W₀ a k₀ : ℕ, 0 < m ∧ 100 ≤ A ∧ 2*b = A ∧ 0 < C ∧ 0 < a ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧ 0 < k₀ ∧
      ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
       20*k < p → 20*l < p → a < p →
       ∃ (f : WP Bool (m+1) K) (B : MvPolynomial Bool K),
         Packet p b C W₀ (k*a) (l*a) a (δ*k*A) (δ*l*A) (outer k) (outer l) f B := by
  obtain ⟨m,A,b,C,W₀,a,k₀,hm,h⟩ := moving_packet_large hδ
  exact ⟨m,A,b,C,W₀,a,k₀,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

theorem fixed_detector {l : ℕ} (hl : 0 < l) :
    ∃ m A b C W₀ a : ℕ, 0 < m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧ 0 < a ∧
      ∀ {k : ℕ}, 51 ≤ k → ∀ hz : a ≤ k,
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
        20*k < p → l < p → k*a < p →
        ∀ {n : ℕ}, (a+1)*(k*a)+k ≤ n →
        ∀ (t : Polynomial K), t.natDegree ≤ n →
        ∀ (κ : Bool → W p (m+1) K),
        ∃ S : Indices m, ∃ g L R V,
          FixedSystem b C W₀ (k*a) a n l (0.03*k*A) (1.20*A) hz κ t S g L R V := by
  obtain ⟨m,A,b,C,W₀,a,hm,h⟩ := fixed_detector_large hl
  exact ⟨m,A,b,C,W₀,a,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

end Consecutive.WittGrid
