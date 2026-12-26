module

public import Runs.ElimCore
public import Runs.FinalShape

/-!
# Eventual domination of the two grid lengths

Each endpoint dominates every fixed multiple of the larger length.
-/

public section
namespace Consecutive.Final.PairShape
open Real Filter Ratio

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ}

private lemma large_of_logs {x k t : ℕ} {m U c : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hk : k ≤ t)
    (hU : 0 < U) (hc : 0 < c)
    (h : m ≤ U*(k*log x))
    (hsmall : (t:ℝ)*log t < 1/(2*U)*m)
    (hsmall' : (t:ℝ)*log c < 1/(2*U)*m) :
    c*t < x := by
  have he : (t:ℝ)*(log c + log t) < 1/(2*U)*m + 1/(2*U)*m := by
    rw [mul_add]
    exact add_lt_add hsmall' hsmall
  have hu : 1/(2*U)*m + 1/(2*U)*m = U⁻¹*m := by field_simp; ring
  rw [hu, lt_inv_mul_iff₀ hU] at he
  have hm := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (log_nat_nonneg x)) hU.le)
  have hlt := lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_left (he.trans_le hm) hU.le) (Nat.cast_nonneg t)
  rw [← log_mul hc.ne' (Nat.cast_ne_zero.mpr ht.ne')] at hlt
  exact (log_lt_log_iff (by positivity) (by positivity)).mp hlt

theorem large_const (h : PairShape x k y l M) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop, c * (max (k n) (l n) : ℕ) < min (x n:ℝ) (y n:ℝ) := by
  obtain ⟨U,hU,hsize⟩ := h.size
  have hu : 0 < U := one_pos.trans_le hU
  filter_upwards [hsize, h.pos, h.max_tendsto.eventually (eventually_gt_atTop 0),
    h.small (1/(2*U)) (by positivity), h.small_const (log c) (1/(2*U)) (by positivity)]
    with n hs hp ht he he'
  exact lt_min (large_of_logs ht hp.1 (le_max_left ..) hu hc hs.1 he he')
    (large_of_logs ht hp.2 (le_max_right ..) hu hc hs.2.2.1 he he')

end Consecutive.Final.PairShape
