module

public import Runs.PriceHeight
public import OAI.NumberTheory.Transcendence.Arith.Scl

/-! A simultaneous choice of numerical parameters. The four large
scales are exactly those used by the OpenAI Lean packet estimates. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Flat Flat.Cap Geometry
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.ABC (Scale)

namespace Stage

theorem second_width (g : Stage) : width g.second.sites = 2 * width g.sites - g.a := by
  have e : g.second.sites = {g.second.A, g.L, g.M, g.second.T} := by
    ext; simp [Placement.sites, second]
  have e' : width {g.second.A, g.L, g.M, g.second.T} =
      (dist g.second.A g.second.L + g.a + dist g.second.M g.second.T +
        dist g.second.A g.second.T) / 2 := by
    have h : -2 ≤ g.a + 2*g.G := by linarith only [g.ha, g.hG]
    simp only [second, Stage.L, Stage.M]
    rw [trapezoid h g.ha, dist_horiz h, sub_zero]
  rw [e, e', g.dist_second_AL, g.dist_second_MT, g.dist_second_AT, g.sites_width, g.dist_AT]
  ring

end Stage

namespace Numeric

variable (σ : Scale)

def scene : Stage where
  a := 1/100
  G := 2 * σ.cmask
  t := 1 / σ.S^40
  ha := by norm_num
  hG := by have := σ.cmask_pos; positivity

def saving : ℝ := (1/100) * σ.beta * σ.lam / 100

def exponent (χ : ℝ) : ℕ := ⌈exp (110 * χ)⌉₊

theorem geom :
    (scene σ).a ≤ 1/20 ∧ 1 ≤ (scene σ).G ∧ 0 < (scene σ).t ∧
    (scene σ).t ^ 2 ≤ 1 ∧ (scene σ).G/2 = σ.cmask ∧
    (scene σ).a * σ.beta * σ.lam = 100 * saving σ := by
  change 1 / 100 ≤ (1:ℝ)/20 ∧ 1 ≤ 2 * σ.cmask ∧ 0 < 1 / σ.S^40 ∧
    (1 / σ.S^40)^2 ≤ 1 ∧ 2 * σ.cmask / 2 = σ.cmask ∧
    1 / 100 * σ.beta * σ.lam = 100 * saving σ
  refine ⟨by norm_num, ?_, ?_, ?_, by ring, by unfold saving; ring⟩
  · scl unfold [Scale.cmask] only [σ.hS]
  · exact one_div_pos.mpr (pow_pos σ.S_pos _)
  · scl only [σ.hS]

theorem err : 100 * (scene σ).gap ≤ saving σ := by
  obtain ⟨-, hg, ht, h, -, -⟩ := geom σ
  refine (scene σ).gap_saving hg ?_ ?_ ht.le
  · nlinarith
  · change 100 * (1 / σ.S^40) ≤ _
    scl unfold [saving, Scale.beta, Scale.lam] only [σ.hS]

theorem width_upper : width (scene σ).sites ≤ 4 * σ.S^20 := by
  let g := scene σ
  have h0 : g.gap ≤ 1/2 := (g.gap_ub (geom σ).2.1).trans
    (by gcongr; exact (geom σ).2.2.2.1)
  have hw : width g.sites = g.gap + (1 + g.a + g.G) := by rw [← g.dist_AT, Stage.gap]; ring
  change width g.sites ≤ _
  rw [hw]
  have hc : g.a = 1/100 := rfl
  have hd : g.G = 2 * σ.S^20 := rfl
  linarith only [h0, hc, hd, one_le_pow₀ (n := 20) σ.one_le_S]

theorem gap_lower : 1 / (6 * σ.S^80) ≤ (scene σ).gap := by
  apply le_trans _ ((scene σ).gap_lb (geom σ).2.2.2.1)
  change 1 / (6 * σ.S^80) ≤ (1 / σ.S^40)^2 / 6
  rw [div_pow, one_pow, ← pow_mul]
  exact le_of_eq (by ring)

theorem fee_small {h : ℝ} (hh : h ≤ σ.n) :
    (scene σ).overhead (toll (scene σ).sites (σ.zeta/5)) h (σ.n * σ.S^5)
      < 83 * (scene σ).gap * (σ.n * σ.B) := by
  have kw := width_upper σ
  have kg := gap_lower σ
  have ku := (scene σ).gap_ub (geom σ).2.1
  have ht := (geom σ).2.2.2.1
  have hu : (scene σ).gap ≤ 1 := by linarith only [ht, ku]
  have ka : dist (scene σ).A (scene σ).T = 1 + 1/100 + 2 * σ.S^20 := (scene σ).dist_AT
  have cap : max (h + (1 + 1/100 + 2 * σ.S^20) * (σ.n * σ.S^5))
      ((width (scene σ).sites + (scene σ).gap) * log 2) ≤ σ.n * σ.S^30 := by
    apply max_le
    · scl only [σ.hS, σ.hn, hh]
    · scl only [σ.hS, σ.hn, kw, hu]
  have fee : toll (scene σ).sites (σ.zeta/5) ≤ σ.S^25 := by
    scl unfold [toll, Scale.zeta] only [σ.hS, kw]
  unfold Stage.overhead
  rw [ka]
  refine lt_of_le_of_lt (add_le_add (add_le_add (add_le_add fee cap) le_rfl) le_rfl) ?_
  scl unfold [Scale.B] only [σ.hS, σ.hn, kw, kg]

theorem cost_small {h : ℝ} (hh : h ≤ σ.n) :
    h + width (scene σ).second.sites * log 2 + (scene σ).a * log 2 ≤
      3 * (saving σ * (σ.n * σ.B)) := by
  have ha : (scene σ).a = 1/100 := rfl
  rw [Stage.second_width, ha]
  scl unfold [saving, Scale.beta, Scale.lam, Scale.B] only [σ.hS, σ.hn, hh, width_upper σ]

theorem test_premium :
    (2 + (scene σ).a + 2*(scene σ).G) * (σ.n * σ.S^5) ≤
    20 * (saving σ * (σ.n * σ.B)) := by
  have ha : (scene σ).a = 1/100 := rfl
  have hG : (scene σ).G = 2 * σ.S^20 := rfl
  rw [ha, hG]
  scl unfold [saving, Scale.beta, Scale.lam, Scale.B] only [σ.hS, σ.hn]

theorem short {h : ℝ} (hh : h ≤ σ.n) :
    1 + 8 * (h + 7 * (scene σ).gap * (σ.n * σ.B)) ≤ exp (σ.n * σ.B) := by
  have hu : (scene σ).gap ≤ 1 := by
    linarith only [(scene σ).gap_ub (geom σ).2.1, (geom σ).2.2.2.1]
  scl unfold [Scale.B] only [σ.hS, σ.hn, hh, hu]

theorem power_budget :
    1200 * positions (σ.n * σ.B) * (width (scene σ).sites + 1) ≤
      exponent (σ.n * σ.B) := by
  scl unfold [positions, exponent, Scale.B] only [σ.hS, σ.hn, width_upper σ]

theorem mass_budget :
    10 * exponent (σ.n * σ.B) ≤ exp (500 * (σ.n * σ.B)) := by
  scl unfold [exponent, Scale.B] only [σ.hS, σ.hn]

end Numeric

end Consecutive.Price
