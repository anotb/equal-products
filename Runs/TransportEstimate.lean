module

public import Runs.FinalTransform
import Runs.PricePrepared
import Runs.ElimDetector

/-!
# The moving common-divisor estimate

The detector applies to all sufficiently late indices at each fixed
digit width, and the obstruction supplies one such width. Take the tilt
equal to its allowed upper bound. A large common divisor would then give
a detector precisely where the obstruction excludes it.
-/

public section
namespace Consecutive.Final

open Filter Real Elim

theorem clean_pair : CleanPair := by
  intro x k y l M h hnc γ hγ hbig
  obtain ⟨U,P,hP⟩ := h.detector hnc hγ hbig
  obtain ⟨ω,hω,hω',hno⟩ := P.eventual_no_frame h
  have he := hP ω hω hω' P.probeTilt P.probeTilt_pos
    (fun n => P.probeTilt*M n) (h.mass_pos.mono fun n hn =>
      ⟨le_rfl, mul_le_of_le_one_left hn.le P.probeTilt_le⟩)
  obtain ⟨n,hf,he'⟩ := (he.and hno).exists
  exact he' _ le_rfl hf.1

/-- The logarithmic gcd of two growing interval products is negligible
under the height and direction hypotheses in `PairEstimate`. -/
theorem pair_estimate : PairEstimate := clean_pair.pairEstimate

end Consecutive.Final
