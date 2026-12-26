module

public import Runs.FinalHigh

@[expose] public section

/-! # The moving-pair estimate and the equal-product application -/

namespace Consecutive.Final

open Ratio Real Filter

/-- The common-divisor estimate used for both #388 and #930.
The direction condition is stated for a full sequence of opposite
signs. It is automatic for incomparable lengths and does not change
the application to ordered intervals. -/
def PairEstimate : Prop :=
  ∀ x k y l : ℕ → ℕ, ∀ M : ℕ → ℝ, Tendsto k atTop atTop → Tendsto l atTop atTop →
    (∀ᶠ n in atTop, 0 < x n ∧ 0 < y n) →
    (∃ U : ℝ, 1 ≤ U ∧ ∀ᶠ n in atTop, M n ≤ U*(k n * log (x n)) ∧
      k n * log (x n) ≤ U*M n ∧ M n ≤ U*(l n * log (y n)) ∧
      l n * log (y n) ≤ U*M n) →
    (∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ↑(max (k n) (l n)) * log ↑(max (k n) (l n)) < ε*M n) →
    (∀ A B : ℕ, 0<A → 0<B → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      c*M n ≤ ↑(max (k n) (l n)) * log (apart (A*x n) (B*y n))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      log (Nat.gcd (P (x n) (k n)) (P (y n) (l n))) < ε*M n

theorem PairEstimate.highPair (h : PairEstimate) : HighPair := by
  intro x k y l tk tl hxy hg hb hs hD
  let M := fun n => k n * log (x n)
  have hp : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n :=
    hxy.mono fun _ hn => ⟨hn.2.1,hn.2.1.trans_le hn.2.2⟩
  have hu : ∀ᶠ n in atTop, M n ≤ 2*(k n * log (x n)) ∧
      k n * log (x n) ≤ 2*M n ∧ M n ≤ 2*(l n * log (y n)) ∧
      l n * log (y n) ≤ 2*M n := by
    filter_upwards [hb (1/2) (by norm_num)] with n hn
    obtain ⟨h₁,h₂⟩ := abs_le.mp hn
    unfold M
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have he : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      ↑(max (k n) (l n)) * log ↑(max (k n) (l n)) < ε*M n := by
    intro ε hε
    filter_upwards [hxy,hg ε⁻¹ (by positivity),tk.eventually (eventually_gt_atTop 0)]
      with n hn hn' hk
    rw [max_eq_left hn.1]
    rw [inv_mul_lt_iff₀ hε] at hn'
    unfold M
    linarith only [mul_lt_mul_of_pos_left hn' (Nat.cast_pos.mpr hk : (0 : ℝ) < k n)]
  have hsep : ∀ A B : ℕ, 0<A → 0<B → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      c*M n ≤ ↑(max (k n) (l n)) * log (apart (A*x n) (B*y n)) := by
    intro A B _ hB
    obtain ⟨c,hc,hc'⟩ := hs A B hB
    refine ⟨c,hc,?_⟩
    filter_upwards [hc',hxy] with n hn hn'
    rw [max_eq_left hn'.1]
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (k n))]
  obtain ⟨n,hu',hd⟩ :=
    ((h x k y l M tk tl hp ⟨2,by norm_num,hu⟩ he hsep (1/2) (by norm_num)).and hD).exists
  unfold M at hu'
  linarith

end Consecutive.Final
