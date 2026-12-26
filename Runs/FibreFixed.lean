module

public import Runs.FibreSlots

/-! # The full integer target array with a common denominator gain -/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre.Margins

open Realize Detect Final.Fixed IntegerProbe Real MvPolynomial

variable {p : Params} {T J N U j L R : ℕ} {P : Prices T J} {ω : ℝ}
    {Λ : Type} {u : Λ → ℤ} {z : Λ → Slot (code p ω P.M L R) → ℤ}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    (h : Margins p P N U j ω)

include h

theorem saving (hu : ∀ l, |u l| ≤ (radius P.g p.k : ℤ)) (hz : ∀ l, Target p (u l) (z l))
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t) :
    ∃ S : Bool → Λ → ProbeIndex I j (registerWidth p P.g j) → ℤ,
      Saving S P (Prices.divisor (shared p P.g) T J J) ∧
      ∀ (K : Type*) [Field K] [CharZero K] (alt : Bool) (l : Λ)
        (v : ProbeIndex I j (registerWidth p P.g j)),
        (S alt l v : K) = targetArray K .x p.B₀ (U * p.k) T J j (registerWidth p P.g j)
          p.n p.b p.m (digitPoly _ .D) (digitPoly _ .Y) I z alt l v := by
  have hn : p.k ≤ p.n := h.regime.degree.symm ▸ Nat.le_mul_of_pos_left _ h.regime.positive
  have hg := (h.regime.divisor (u := 0) (by simp)).2.2
  rw [← h.gamma] at hg
  exact saving_of_target_data (x := p.x) (D₀ := p.D) (y := p.y) (b := p.b) (m := p.m)
    (h := radius P.g p.k) (z := z) (X₀ := fun l => p.X₀ (u l))
    (fun l => (hz l).x) (fun l => eval_target_digits (hz l) .D)
    (fun l => eval_target_digits (hz l) .Y) h.regime.adm.n h.n_le
    (h.regime.radius_small.trans hn) (fun l => (Regime.x_offset (hu l)).1)
    (fun l => (Regime.x_offset (hu l)).2) h.t_pos (h.index_slot hI) h.width_le h.orders.2.1
    h.regime.shared_pos hg (fun l => h.target (hz l) (hu l))
    (fun l => h.target_multiplier (hz l) (hu l)) (h.target_rows hI)
    (fun _ ha _ hc => h.tags ha hc)

end Consecutive.Fibre.Margins
