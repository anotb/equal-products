module

public import Runs.ExtremaBasic
public import Runs.Ratio

@[expose] public section

namespace Consecutive.Extrema

open Polynomial

theorem aeval_poly_nat (a k x : ℕ) : aeval (x:ℚ) (poly a k) = (↑(a * Ratio.P x k) : ℚ) := by
  simp [poly, Ratio.P, eval_prod]

end Consecutive.Extrema
