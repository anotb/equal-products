module

public import Runs.CRTFixedReady

/-! The calibrated one-axis interpolation model gives the required readout
for each sufficiently large ordinary degree. -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open NumberField Realize Detect IntegerProxy IntegerProbe Price Real Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {l : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M : ℝ}
    (r : Ready f p s.ω M)
    {K : Type} [Field K] [NumberField K] {Q : ProbeParameters} [Fintype Q.Target]
    {T : ℕ} {x : Q.I × Q.Target → Label f p s.ω M → 𝓞 K}

open OAI.NumberTheory.Transcendence.Arith (PPlace)

variable {E : Q.I → ℕ → 𝓞 K → 𝓞 K → Prop} {S : Finset ℕ}
   {z : Q.I × Q.Target → Option (Label f p s.ω M) → 𝓞 K}

include r in
theorem index_limit {T : ℕ} (hT : 0 < T)
    (a : Bool) (e : Label f p s.ω M →₀ ℕ) (he : e ∈ r.setup.rows T a) :
    e .x < (f.U * p.k)*T := by
  have pl := r.setup.plan s.aperture (by rw [r.cap_eq]; exact s.small)
  have hu := r.setup.cutoff_degree
  rw [r.cutoff_eq] at hu
  exact r.setup.row_lt pl hu hT a he

theorem layout_matches
    (D : r.setup.Matrices Q (f.U*p.k) T ⌊s.ρ*T⌋₊ x)
    (hρ : Q.σ.rho ≤ s.ρ/2) (hT : 0 < T)
    (hL : FixedSetup.tagSize Q ⌊s.ρ*T⌋₊ ≤ (f.U*p.k)*T)
    (hp : ∀ ℓ ∈ S, f.U*p.k < ℓ)
    (h : ∀ ℓ ∈ S, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers Q,
      (∀ a b, E i.val (Q.prec T) a b → w.val.abv ((b:K)-a) ≤ w.val.abv ((ℓ:K)^(Q.prec T))) ∧
      ∀ l k, w.val.abv ((x (Q.star,l) k : K) - x (i.val,l) k) ≤ w.val.abv (ℓ:K)) :
    Readout.Matches Q T E S D.W D.S := by
  have hn := r.setup.cutoff_n
  rw [r.cutoff_eq] at hn
  exact (s.on_fibre r D).matches (Numeric.prec_le Q T hρ rfl rfl)
    hn hT (s.index_limit r hT) hL hp h

variable [DecidableEq Q.Target] [Nonempty Q.Target]

include r in
theorem layouts
    (hσ : Q.σ = s.R.σ) (hcard : Fintype.card Q.Target = Fintype.card (Index f p))
    (hx : ∀ i, Function.Injective (fun l => x (i,l) .x)) :
    ∀ᶠ T : ℕ in atTop,
      1 ≤ s.ρ*T → FixedSetup.tagSize Q ⌊s.ρ*T⌋₊ ≤ (f.U*p.k)*T →
      ∀ D : r.setup.Matrices Q (f.U*p.k) T ⌊s.ρ*T⌋₊ x,
      Readout.Certified T D.S z → Readout.Matches Q T E S D.W D.S →
      (∃ a d, Readout.Entries T D.W D.S a d) →
      Nonempty (Readout.Plan Q T z E S (2*Fintype.card (Label f p s.ω M)) 3
        (2*Fintype.card (Label f p s.ω M)+1)) := by
  have pl := r.setup.plan s.aperture (by rw [r.cap_eq]; exact s.small)
  have hΓ := (le_add_of_nonneg_right r.regime.gpos.le).trans r.setup.cost_le
  have hδ : s.δ ≤ Fintype.card Q.Target * xWeight p M := by
    rw [hcard]
    exact s.δ_count r
  have hb : Fintype.card Q.Target * xWeight p M ≤ 3 := by
    rw [hcard]
    exact r.count_upper.trans (by norm_num)
  have he : ∀ t : {z : Label f p s.ω M // z ≠ .x},
      s.δ ≤ slotWeight (f.len p s.ω M) (xWeight p M) s.ω t.val := by
    rintro ⟨t, ht⟩
    cases t
    · exact False.elim (ht rfl)
    all_goals exact s.δ_le
  filter_upwards [Consecutive.Label.axis_size (Fintype.card Q.Target) pl hΓ r.setup.slot_pos,
    eventually_gt_atTop 0] with T hs hT hρ hL D hc hm hp
  obtain ⟨a,d,hp⟩ := hp
  exact Binomial.plan_of_axis (Binomial.axis (.x : Label f p s.ω M))
    pl hΓ r.setup.slot_pos r.setup.slot_le hρ rfl rfl s.δ_pos hδ he hb hx
    r.setup.adm.clearing hL (s.index_limit r hT) D hc hm hp
    (by rw [hσ]; exact s.channels r) hs.1 hs.2.1 hs.2.2

end Consecutive.Final.Fixed.Frame.Schedule
