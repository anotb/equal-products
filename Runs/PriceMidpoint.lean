module

public import Runs.PricePlacement
public import OAI.NumberTheory.ABC.Cost.UpperBasic

/-! Exact midpoint identity for the coefficient of the shared evaluation index.
Use the collapsed endpoint on the right in the upper-price inequality
so that the loss depends only on the short side. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Flat.Cap Geometry Placement

namespace Stage

variable (g : Stage)

theorem dist_second_AT : dist g.second.A g.second.T = 2 + g.a + 2*g.G := by
  rw [second, dist_horiz (by linarith [g.ha, g.hG])]
  ring

theorem dist_second_AL : dist g.second.A g.second.L = 2 * dist g.A g.L := by
  rw [g.dist_AL]
  simp only [second, L, Scene.dist_pt]
  rw [show (0 - -2 : ℝ)^2 + (g.t - -g.t)^2 = 2^2 * (1 + g.t^2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem dist_second_MT : dist g.second.M g.second.T = 2 * dist g.M g.T := by
  simp only [second, M, T, Scene.dist_pt]
  rw [show (g.a + 2*g.G - g.a)^2 + (-g.t - g.t)^2 =
    2^2 * ((g.a + g.G - g.a)^2 + (0 - g.t)^2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem dist_second_LT : dist g.second.L g.second.T = 2 * dist g.L g.P := by
  simp only [second, L, P, Scene.dist_pt]
  rw [show (g.a + 2*g.G - 0)^2 + (-g.t - g.t)^2 =
    2^2 * ((g.G + g.a/2 - 0)^2 + (0 - g.t)^2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem second_eval : g.second.evals = {g.L, g.M, g.second.T} := by
  ext
  simp [Placement.evals, second]

theorem second_eval_width :
    width g.second.evals = (g.a + 2 * dist g.M g.T + 2 * dist g.L g.P) / 2 := by
  rw [g.second_eval, width_triangle, perim3, g.dist_LM, dist_comm g.second.T g.L]
  change (g.a + dist g.second.M g.second.T + dist g.second.L g.second.T) / 2 = _
  rw [g.dist_second_MT, g.dist_second_LT]

theorem eval_midpoint : width g.first.evals + width g.second.evals =
    2 * width g.base.evals := by
  change width g.first.evals + width g.second.evals = 2 * width g.evals
  rw [g.first_eval_width, g.second_eval_width, g.eval_width, g.dist_PT, dist_comm g.P g.L]
  ring

theorem ref_midpoint (x y z u v : ℝ) :
    g.first.ref x y z u v + g.second.ref x y z u v = 2 * g.base.ref x y z u v := by
  rw [first_ref, Placement.ref, dist_second_AL, dist_second_MT, dist_second_AT,
    show dist g.second.L g.second.M = g.a from g.dist_LM, Placement.ref,
    show dist g.base.L g.base.M = g.a from g.dist_LM,
    show dist g.base.A g.base.T = 1 + g.a + g.G from g.dist_AT,
    show dist g.base.A g.base.L = dist g.A g.L from rfl,
    show dist g.base.M g.base.T = dist g.M g.T from rfl]
  have hw := g.eval_midpoint
  rw [g.first_eval_width] at hw
  linear_combination u * hw

end Stage

namespace Placement

def sitesMap (p : Placement) : Fin 5 → Plane := ![p.A,p.L,p.M,p.P,p.T]

def stencil (I C A D V B R F : Type) : Layout (Fin 5) (Output I C A D V B R F) :=
  ((Layout.atom 2 (Tag I)).prod ((Layout.atom 2 C).prod
    (((Layout.atom 0 A).prod ((Layout.atom 1 D).prod ((Layout.atom 1 V).prod
      ((Layout.atom 3 V).prod (Layout.atom 4 B))))).prod (Layout.atom 4 R)))).prod
    (Layout.wire 0 4 F)

theorem map_stencil (p : Placement) (I C A D V B R F : Type) :
    (stencil I C A D V B R F).map p.sitesMap = p.output I C A D V B R F := by
  simp only [sitesMap, stencil, Layout.map_prod, Layout.map_atom, Layout.wire]
  rfl

end Placement

namespace Stage

variable (g : Stage)

theorem sites_midpoint : (2 : ℝ)⁻¹ • g.second.sitesMap +
    (2 : ℝ)⁻¹ • g.first.sitesMap = g.base.sitesMap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [first, second, base, sitesMap, A, L, M, P, T, pt, Scene.pt] <;> ring

variable {K I C A D V B R F : Type} [Field K] [Finite I] [Finite C] [Finite A] [Finite D]
  [Finite V] [Finite B] [Finite R] [Finite F]
variable {p : UpperPrice K} {w : ℝ} {n : ℕ}

theorem cheap_midpoint (mid : p.HasMid w n) (hw : g.a ≤ w)
    (hn : Nat.card (Output I C A D V B R F) ≤ n) {Z : Output I C A D V B R F → K}
    {r t : ℝ} (hr : p.Cheap (g.first.output I C A D V B R F) Z r)
    (ht : p.Cheap (g.second.output I C A D V B R F) Z t) :
    p.Cheap (g.base.output I C A D V B R F) Z ((t + r + g.a * log 2) / 2) := by
  have hf := g.first.supp_output I C A D V B R F
  rw [← map_stencil] at hr ht hf
  have h := mid ht hr (by rw [g.first_sites]; simp) hf (g.first_width.le.trans hw) hn
  rwa [g.sites_midpoint, map_stencil, g.first_width] at h

/-- The gain of 25u at the collapsed placement covers the 20u
loss and 3u of overhead, leaving u at the midpoint. -/
theorem cheap_error (mid : p.HasMid w n) (hw : g.a ≤ w)
    (hn : Nat.card (Output I C A D V B R F) ≤ n) {Z : Output I C A D V B R F → K}
    {x y z b q u r : ℝ}
    (hr : p.Cheap (g.first.output I C A D V B R F) Z (g.first.ref x y z b q - 25*u))
    (ht : p.Cheap (g.second.output I C A D V B R F) Z (g.second.ref x y z b q + 20*u + r))
    (hcost : r + g.a * log 2 ≤ 3 * u) :
    p.Cheap (g.base.output I C A D V B R F) Z (g.base.ref x y z b q - u) := by
  refine (g.cheap_midpoint mid hw hn hr ht).mono ?_
  linarith only [hcost, g.ref_midpoint x y z b q]

end Stage

end Consecutive.Price
