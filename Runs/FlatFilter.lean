module

public import Runs.FlatMass
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Weight of integral jets modulo a polynomial

Give F weight two and its derivative weight one. Each Hasse differentiation
can decrease weight by at most one, modulo F. The witnesses retain bounds
on degree and coefficient mass without division in a number field.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

/-- A polynomial and its derivatives through order `s` with controlled quotients
by the remaining powers of the derivative of `F`, modulo `F`. -/
structure Filtered (F : ℤ[X]) (s : ℕ) (P : ℤ[X]) (w d M : ℕ) : Prop where
  degree : P.natDegree ≤ d
  size : mass P ≤ M
  jet : ∀ k ≤ s, ∀ u ≤ w - k, ∃ Q : ℤ[X],
    F ∣ hasseDeriv k P - F.derivative ^ u * Q ∧ Q.natDegree ≤ d ∧ mass Q ≤ M

namespace Filtered

variable {F P Q : ℤ[X]} {s w v d e M N : ℕ}

theorem mono (h : Filtered F s P w d M) (hd : d ≤ e) (hM : M ≤ N) :
    Filtered F s P w e N := by
  refine ⟨h.degree.trans hd, h.size.trans hM, ?_⟩
  intro k hk u hu
  obtain ⟨B, hB, hBd, hBM⟩ := h.jet k hk u hu
  exact ⟨B, hB, hBd.trans hd, hBM.trans hM⟩

theorem sub (h : Filtered F s P w d M) (g : Filtered F s Q w d N) :
    Filtered F s (P - Q) w d (M + N) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.degree g.degree), (mass_sub _ _).trans
    (Nat.add_le_add h.size g.size), ?_⟩
  intro k hk u hu
  obtain ⟨B, hB, hBd, hBM⟩ := h.jet k hk u hu
  obtain ⟨C, hC, hCd, hCN⟩ := g.jet k hk u hu
  refine ⟨B - C, ?_, (natDegree_sub_le _ _).trans (max_le hBd hCd),
    (mass_sub _ _).trans (Nat.add_le_add hBM hCN)⟩
  rw [map_sub, mul_sub, sub_sub_sub_comm]
  exact dvd_sub hB hC

theorem mul (h : Filtered F s P w d M) (g : Filtered F s Q v e N) :
    Filtered F s (P * Q) (w + v) (d + e) ((s + 1) * (M * N)) := by
  classical
  refine ⟨natDegree_mul_le_of_le h.degree g.degree,
    (mass_mul _ _).trans ((Nat.mul_le_mul h.size g.size).trans (Nat.le_mul_of_pos_left _ (by omega))),
    ?_⟩
  intro k hk u hu
  have split : ∀ ij ∈ Finset.antidiagonal k, ∃ B : ℤ[X],
      F ∣ hasseDeriv ij.1 P * hasseDeriv ij.2 Q - F.derivative ^ u * B ∧
      B.natDegree ≤ d + e ∧ mass B ≤ M * N := by
    intro ⟨i, j⟩ hij
    have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
    let a := min u (w - i)
    have ha : a ≤ w - i := min_le_right _ _
    have hb : u - a ≤ v - j := by unfold a; omega
    have hu' : u = a + (u - a) := by unfold a; omega
    obtain ⟨B, hB, hBd, hBM⟩ := h.jet i (by omega) a ha
    obtain ⟨C, hC, hCe, hCN⟩ := g.jet j (by omega) (u - a) hb
    refine ⟨B * C, ?_, natDegree_mul_le_of_le hBd hCe,
      (mass_mul _ _).trans (Nat.mul_le_mul hBM hCN)⟩
    rw [hu', pow_add, mul_mul_mul_comm _ _ B]
    exact dvd_mul_sub_mul hB hC
  choose! B hB hBd hBM using split
  refine ⟨∑ ij ∈ Finset.antidiagonal k, B ij, ?_,
    natDegree_sum_le_of_forall_le _ _ hBd, ?_⟩
  · rw [hasseDeriv_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum hB
  · refine (mass_sum _ _).trans ((Finset.sum_le_sum hBM).trans ?_)
    rw [Finset.sum_const, smul_eq_mul, Finset.Nat.card_antidiagonal]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hk)

theorem pow_mul (h : Filtered F s P w d M) (g : Filtered F s Q v e N) (n : ℕ) :
    Filtered F s (P ^ n * Q) (n * w + v) (n * d + e) (((s + 1) * M) ^ n * N) := by
  induction n with
  | zero => simpa using g
  | succ n ih =>
    rw [pow_succ', mul_assoc, Nat.succ_mul, Nat.succ_mul, pow_succ']
    convert h.mul ih using 1 <;> ring

theorem raw (F P : ℤ[X]) (s : ℕ) :
    Filtered F s P 0 P.natDegree (2 ^ P.natDegree * mass P) := by
  refine ⟨le_rfl, Nat.le_mul_of_pos_left _ (by positivity), ?_⟩
  intro k _ u hu
  have : u = 0 := by omega
  refine ⟨hasseDeriv k P, by simp [this],
    (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _), mass_hasseDeriv _ _⟩

end Filtered

/-- A common bound for the differentiated factors F and F'. -/
def factorMass (F : ℤ[X]) : ℕ :=
  1 + 2 ^ F.natDegree * (2 ^ F.natDegree * mass F)

theorem one_le_factorMass (F : ℤ[X]) : 1 ≤ factorMass F := Nat.le_add_right _ _

theorem raw_le_factorMass (F : ℤ[X]) :
    2 ^ F.natDegree * mass F ≤ factorMass F :=
  (Nat.le_mul_of_pos_left _ (show 0 < 2 ^ F.natDegree by positivity)).trans
    (Nat.le_add_left _ _)

theorem derivative_le_factorMass (F : ℤ[X]) :
    2 ^ F.derivative.natDegree * mass F.derivative ≤ factorMass F := by
  have h : mass F.derivative ≤ 2 ^ F.natDegree * mass F :=
    by simpa using mass_hasseDeriv F 1
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    ((natDegree_derivative_le F).trans (Nat.sub_le _ _))) h).trans (Nat.le_add_left _ _)

theorem filtered_derivative (F : ℤ[X]) (s : ℕ) :
    Filtered F s F.derivative 1 F.natDegree (factorMass F) := by
  have h := (Filtered.raw F F.derivative s).mono
    ((natDegree_derivative_le F).trans (Nat.sub_le _ _)) (derivative_le_factorMass F)
  refine ⟨h.degree, h.size, ?_⟩
  intro k hk u hu
  by_cases h0 : u = 0
  · exact h.jet k hk u (by omega)
  have hk0 : k = 0 := by omega
  have hu1 : u = 1 := by omega
  exact ⟨1, by simp [hk0, hu1], by simp, by simpa using one_le_factorMass F⟩

theorem filtered_self (F : ℤ[X]) (s : ℕ) :
    Filtered F s F 2 F.natDegree (factorMass F) := by
  have h := (Filtered.raw F F s).mono le_rfl (raw_le_factorMass F)
  refine ⟨h.degree, h.size, ?_⟩
  intro k hk u hu
  by_cases h0 : u = 0
  · exact h.jet k hk u (by omega)
  by_cases hk0 : k = 0
  · exact ⟨0, by simp [hk0], by simp, by simp⟩
  have hk1 : k = 1 := by omega
  have hu1 : u = 1 := by omega
  exact ⟨1, by simp [hk1, hu1], by simp, by simpa using one_le_factorMass F⟩

end Consecutive.Flat
