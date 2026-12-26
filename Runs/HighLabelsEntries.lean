module

public import Runs.HighLabelsScale

/-!
# Quantitative estimates for the integer division table
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open Real

theorem natAbs_real (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem natAbs_mono {x y : ℤ} (h : x.natAbs ≤ y.natAbs) : |(x:ℝ)| ≤ |(y:ℝ)| := by
  rw [← natAbs_real, ← natAbs_real]
  exact Nat.cast_le.mpr h

theorem block_natAbs_le {k : ℕ} (z : ℤ) :
    (block (WittGrid.inner k) z).natAbs ≤ (z.natAbs+2*k)^(4*k+1) := by
  have hc : (WittGrid.inner k).card = 4*k+1 := by rw [WittGrid.inner,Int.card_Icc]; omega
  change Int.natAbsHom (∏ i ∈ WittGrid.inner k, (z+i)) ≤ _
  rw [map_prod,← hc]
  apply Finset.prod_le_pow_card
  intro i hi
  rw [WittGrid.inner, Finset.mem_Icc] at hi
  apply (Int.natAbs_add_le ..).trans
  omega

theorem block_bound {k : ℕ} (z : ℤ) {H : ℝ}
    (h : |(z:ℝ)| + 2*k ≤ exp H) :
    |((block (WittGrid.inner k) z:ℤ):ℝ)| ≤ exp ((4*k+1)*H) := by
  rw [← natAbs_real]
  apply (Nat.cast_le.mpr (block_natAbs_le z (k:=k))).trans
  have he : ((↑(4*k+1:ℕ)):ℝ) = 4*k+1 := by push_cast; rfl
  rw [← he, exp_nat_mul, Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  push_cast
  rw [natAbs_real]
  exact h

theorem node_bound {k X : ℕ} {u : ℤ} (hk : 0 < k) (h : 3*k+1 ≤ X) (hu : |u| ≤ k) :
    |(((X:ℤ)+u:ℤ):ℝ)| + 2*k ≤ exp (2*log X) := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h2 : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have h3 : |(X:ℤ)+u|+2*k ≤ 2*X := by
    rw [abs_le] at hu
    have ha : (0:ℤ) ≤ X + u := by omega
    rw [abs_of_nonneg ha]
    omega
  have h4 := (Int.cast_le (R:=ℝ)).mpr h3
  push_cast at h4
  rw [two_mul (log (X:ℝ)),exp_add,exp_log hx]
  push_cast
  exact h4.trans (mul_le_mul_of_nonneg_right h2 hx.le)

theorem aux_amount {k X : ℕ} {u : ℤ} {U M : ℝ}
    (hk : 0 < k) (h : 3*k+1 ≤ X) (hu : |u| ≤ k)
    (hU : (k:ℝ)*log X ≤ U*M) :
    |((block (WittGrid.inner k) ((X:ℤ)+u):ℤ):ℝ)| ≤ exp (10*U*M) := by
  apply (block_bound _ (node_bound hk h hu)).trans (exp_le_exp.mpr ?_)
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hx := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ k by exact_mod_cast hk) hl
  linarith

variable {a : Data ι} {z : Bool → ℤ} {D : ℕ} {R M : ℝ}

theorem left_bound {H : Bool → ℝ} (hd : (D : ℝ) ≤ exp R)
    (hz : ∀ i, |(z i:ℝ)| ≤ exp (H i)) (a : Data ι) (i : ι) :
    |(a.left z D i:ℝ)| ≤ exp (a.b*R+a.e i false*H false+a.e i true*H true) := by
  simp only [Data.left,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow,
    abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ _), exp_add,exp_nat_mul]
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hd _)
      (pow_le_pow_left₀ (abs_nonneg _) (hz false) _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) (hz true) _) (by positivity) (by positivity)

theorem raw_target_bound {X : Bool → ℕ} {u : Bool → ℤ} {U : ℝ} {R : Entry ι → ℝ}
    (hm : 0 ≤ M) (hd : log D ≤ R divSlot * M)
    (hk : ∀ i, 0 < a.k i)
    (hx : ∀ i, 3*a.k i+1 ≤ X i)
    (hu : ∀ i, |u i| ≤ a.k i)
    (hU : ∀ i, (a.k i:ℝ)*log (X i) ≤ U*M)
    (ha : ∀ i, 10*U ≤ R (auxSlot i))
    (hq : ∀ i, a.b * (R divSlot * M) +
      a.e i false * (2*log (X false)) + a.e i true * (2*log (X true)) ≤ R (quoSlot i)*M)
    (ht : eval (fun i => (X i:ℤ)+u i) a.t ≠ 0)
    (hr : ∀ i, |(eval (fun j => (X j:ℤ)+u j) a.t:ℝ)| ≤ exp (R (remSlot i)*M)) :
    ∀ e, |(a.target (fun i => (X i:ℤ)+u i) D e:ℝ)| ≤ exp (R e*M) := by
  have hdiv : (D : ℝ) ≤ exp (R divSlot*M) := by
    by_cases hD : D = 0
    · rw [hD,Nat.cast_zero]; exact (exp_pos _).le
    · exact (log_le_iff_le_exp (by positivity)).mp hd
  rintro (_|i|⟨i,j⟩)
  · change |((D:ℤ):ℝ)| ≤ _
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hdiv
  · apply (natAbs_mono (a.target_aux_bound _ D i)).trans
    exact (aux_amount (hk i) (hx i) (hu i) (hU i)).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ha i) hm))
  · cases i
    · exact (natAbs_mono (a.target_rem_bound _ D j ht).le).trans (hr j)
    · apply (natAbs_mono (a.target_quo_bound _ D j)).trans
      refine (left_bound (H:=fun i => 2*log (X i)) hdiv ?_ a j).trans (exp_le_exp.mpr (hq j))
      intro i
      exact le_trans (le_add_of_nonneg_right (by positivity)) (node_bound (hk i) (hx i) (hu i))

end Consecutive.HighLabels
