module

public import Runs.ElimAdmissible

/-!
# Sequence estimates for the two-length detector
-/

public section
namespace Consecutive.Final.PairShape
open Real Filter Ratio Elim

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {ε c U γ ω : ℝ}

lemma endpoints_large (h : PairShape x k y l M) :
    ∀ᶠ n in atTop, 3*k n + 1 ≤ x n ∧ 3*l n + 1 ≤ y n := by
  filter_upwards [h.large_const 3 (by norm_num)] with n hn
  have a : 3 * max (k n) (l n) < min (x n) (y n) := by exact_mod_cast hn
  constructor <;> omega

lemma endpoint_logs (h : PairShape x k y l M) (hε : 0 < ε) :
    ∀ᶠ n in atTop, log 2 ≤ ε*log (x n) ∧ log 2 ≤ ε*log (y n) := by
  filter_upwards [h.endpoints_large,
    (log_k_tendsto.comp h.fst).eventually (eventually_ge_atTop (log 2/ε)),
    (log_k_tendsto.comp h.snd).eventually (eventually_ge_atTop (log 2/ε))]
    with n hs hx hy
  rw [mul_comm ε,mul_comm ε,← div_le_iff₀ hε,← div_le_iff₀ hε]
  exact ⟨hx.trans (log_mono_nat (by omega : k n ≤ x n)),
    hy.trans (log_mono_nat (by omega : l n ≤ y n))⟩

lemma endpoints_constant (h : PairShape x k y l M) (P : Plan U γ) (hc : 0 < c) :
    ∀ᶠ n in atTop, 4*(P.N:ℝ)*(max (k n) (l n) : ℕ) ≤ c*min (x n:ℝ) (y n:ℝ) := by
  have hp := P.N_pos
  filter_upwards [h.large_const (4*(P.N:ℝ)/c) (by positivity)] with n hn
  rw [← mul_div_right_comm] at hn
  exact ((div_lt_iff₀ hc).mp hn).le.trans_eq (mul_comm ..)

lemma error_small (h : PairShape x k y l M) (P : Plan U γ) (c : ℝ) (hω : 0 < ω) :
    ∀ᶠ n in atTop,
      (Direction.logError P.e c+log 2) *
        (Direction.cap P.e * (P.N:ℝ) * (max (k n) (l n) : ℕ)) ≤ ω*M n := by
  filter_upwards [h.small_const
    ((Direction.logError P.e c+log 2) * (Direction.cap P.e * (P.N:ℝ))) ω hω] with n hn
  rw [mul_comm (↑(max (k n) (l n) : ℕ):ℝ),mul_assoc] at hn
  exact hn.le

lemma log_room (h : PairShape x k y l M) (hω : 0 < ω) (hε : 0 < ε) :
    ∀ᶠ n in atTop, log 3 ≤ ω * (ε * M n) := by
  filter_upwards [h.max_tendsto.eventually (eventually_ge_atTop 1),
    h.small_const (log 3) (ω*ε) (by positivity)] with n hk he
  rw [← mul_assoc]
  exact (le_mul_of_one_le_left (log_nonneg (by norm_num))
    (Nat.one_le_cast.mpr hk)).trans he.le

lemma axis_small {u : ℕ → ℕ} (P : Plan U γ) (ht : Tendsto u atTop atTop) :
    ∀ᶠ n in atTop, P.e < u n ∧ P.k₀ ≤ u n ∧ P.D ≤ u n ∧
      ∀ w : ℝ, 0 ≤ w → u n * w ≤ U → w ≤ 1 ∧ P.e*w ≤ P.g := by
  have hg := P.saving
  filter_upwards [ht.eventually (eventually_gt_atTop P.e),
    ht.eventually (eventually_ge_atTop P.k₀),ht.eventually (eventually_ge_atTop P.D),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop U),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop (P.e*U/P.g))]
    with n hn hk hd hU hh
  refine ⟨hn,hk,hd,fun w _ hw => ?_⟩
  change U ≤ (u n:ℝ) at hU
  change (P.e:ℝ)*U/P.g ≤ (u n:ℝ) at hh
  have hu : 0 < (u n:ℝ) := P.U_pos.trans_le hU
  refine ⟨le_of_mul_le_mul_left (by rw [mul_one]; exact hw.trans hU) hu, ?_⟩
  apply le_of_mul_le_mul_left _ hu
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg P.e)).trans ((div_le_iff₀ hg).mp hh)

end Consecutive.Final.PairShape
