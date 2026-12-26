module

public import Runs.CRTFixedPlan
public import Runs.DecodeModel
public import Runs.FinalSchedule
public import Runs.LabelSizes

/-! The ordinary detector, its Taylor rows and the numerical budget use
the same weighted index sets. -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open NumberField Realize Detect IntegerProxy IntegerProbe Price Real Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {l : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M : ℝ}
    (r : Ready f p s.ω M)
    {K : Type} [Field K] [NumberField K] {Q : ProbeParameters} [Fintype Q.Target]
    {T : ℕ} {x : Q.I × Q.Target → Label f p s.ω M → 𝓞 K}

theorem rows (T : ℕ) (a : Bool) (e : Label f p s.ω M →₀ ℕ)
    (he : e ∈ r.setup.rows T a) :
    Finsupp.weight (slotWeight (f.len p s.ω M) (xWeight p M) s.ω) e ≤
      (s.prices r T).budget a := by
  have h := (Decode.mem_rowset r.setup.slot_pos).mp he
  change _ ≤ Decode.budget _ f.g (fixedC p f.A f.C₀ f.W₀ f.N f.R) T a at h
  rw [r.cap_eq] at h
  cases a <;> exact h

omit [NumberField K] in
theorem on_fibre (D : r.setup.Matrices Q (f.U*p.k) T ⌊s.ρ*T⌋₊ x) :
    Binomial.OnFibre (⌊s.ρ*T⌋₊/2) D.W D.S .x p.B₀ (f.U*p.k) T p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y) x :=
  Rank.FibrePair.Model.on_fibre D

end Consecutive.Final.Fixed.Frame.Schedule
