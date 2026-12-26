module

public import Runs.Endpoint
public import Runs.RatioLow

@[expose] public section

/-! # The polynomial endpoint case of equal factorial products -/

namespace Consecutive.Endpoint

open Filter Real Consecutive.Ratio

/-- No two disjoint blocks have equal scaled products at large maximum
length when the endpoints grow at most polynomially in that length. -/
theorem eventually_no_low {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k → x+k ≤ y →
      log ↑(y+l) ≤ C*log k → a * P x k ≠ b * P y l :=
  Consecutive.Ratio.eventually_no_low mangoldtLaw ha hb C hC

end Consecutive.Endpoint
