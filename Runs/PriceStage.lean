module

public import Runs.PriceGeometry

/-! Placement of the masks, transport, auxiliary columns and ordinary rows.
The extra site P is inside the segment AT and can be supplied for free. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Flat.Cap Geometry

structure Stage where
  a : ℝ
  G : ℝ
  t : ℝ
  ha : 0 ≤ a
  hG : 0 ≤ G

namespace Stage

variable (g : Stage)

def A (_g : Stage) := pt (-1) 0

def L := pt 0 g.t

def M := pt g.a g.t

def P := pt (g.G + g.a/2) 0

def T := pt (g.a + g.G) 0

def sites : Finset Plane := {g.A, g.L, g.M, g.P, g.T}

def evals : Finset Plane := {g.L, g.M, g.P, g.T}

def gap := width g.sites - dist g.A g.T

@[simp] theorem A_mem : g.A ∈ g.sites := by simp [sites]
@[simp] theorem L_mem : g.L ∈ g.sites := by simp [sites]
@[simp] theorem M_mem : g.M ∈ g.sites := by simp [sites]
@[simp] theorem P_mem : g.P ∈ g.sites := by simp [sites]
@[simp] theorem T_mem : g.T ∈ g.sites := by simp [sites]

theorem sites_ne : g.sites.Nonempty := ⟨g.A, g.A_mem⟩

theorem P_between : g.G + g.a/2 ∈ Set.Icc (-1 : ℝ) (g.a + g.G) := by
  constructor <;> linarith [g.ha, g.hG]

theorem dist_AP : dist g.A g.P = 1 + g.G + g.a/2 := by
  rw [A, P, dist_horiz g.P_between.1]
  ring

theorem dist_PT : dist g.P g.T = g.a/2 := by
  rw [P, T, dist_horiz g.P_between.2]
  ring

theorem dist_AT : dist g.A g.T = 1 + g.a + g.G := by
  rw [A, T, dist_horiz (g.P_between.1.trans g.P_between.2)]
  ring

theorem dist_LM : dist g.L g.M = g.a := by
  rw [L, M, dist_horiz g.ha, sub_zero]

theorem dist_AL : dist g.A g.L = Real.sqrt (1 + g.t ^ 2) := by
  rw [A, L, Scene.dist_pt]
  simp

theorem dist_MT : dist g.M g.T = Real.sqrt (g.G ^ 2 + g.t ^ 2) := by
  rw [M, T, Scene.dist_pt]
  simp

theorem dist_AM : dist g.A g.M = Real.sqrt ((1 + g.a)^2 + g.t ^ 2) := by
  rw [A, M, Scene.dist_pt]
  simp [add_comm]

theorem sites_width :
    width g.sites = (dist g.A g.L + g.a + dist g.M g.T + dist g.A g.T) / 2 := by
  have e : g.sites = insert g.P {g.A, g.L, g.M, g.T} := by ext; simp [sites]; tauto
  rw [e, P, width_along (s := {g.A,g.L,g.M,g.T}) (t := 0) (x := -1) (y := g.a + g.G)
      (by simp [A]) (by simp [T]) g.P_between,
    g.dist_AT, A, L, M, T, trapezoid (g.P_between.1.trans g.P_between.2) g.ha]
  ring

theorem eval_width :
    width g.evals = (dist g.P g.L + g.a + dist g.M g.T + dist g.P g.T) / 2 := by
  have e : g.evals = ({g.P, g.L, g.M, g.T} : Finset Plane) := by ext; simp [evals]; tauto
  rw [e, P, L, M, T, trapezoid g.P_between.2 g.ha, dist_horiz g.P_between.2, sub_zero]

theorem core_width :
    width {g.A, g.M, g.P, g.T} = width {g.A, g.M, g.T} := by
  rw [show ({g.A, g.M, g.P, g.T} : Finset Plane) = insert g.P {g.A, g.M, g.T} by
    ext; simp; tauto]
  exact width_along (by simp [A]) (by simp [T]) g.P_between

/-- Direct sum on the four readers L, M, P, T. -/
theorem eval_bonus : Bonus g.sites {g.L, g.M, g.P, g.T} := by
  refine @bonus_insert {g.L, g.M, g.P, g.T} g.L g.P g.A (by simp) (by simp) ?_
  change width g.sites = width g.evals + _
  rw [g.sites_width, g.eval_width, dist_comm g.L g.A, dist_comm g.P g.A, dist_comm g.L g.P,
      g.dist_PT, g.dist_AP, g.dist_AT]
  ring

/-- Direct sum on A, M, T before the packet wire is attached. -/
theorem position_bonus : Bonus g.sites {g.A, g.M, g.T} := by
  refine @bonus_step g.sites {g.A, g.M, g.T} g.A g.T g.P
    (by simp) (by simp) g.P_mem ?_ ?_
  · rw [show insert g.P {g.A,g.M,g.T} = ({g.A,g.M,g.P,g.T} : Finset Plane) by
      ext; simp; tauto]
    rw [g.core_width, dist_comm g.T g.P, g.dist_PT, g.dist_AP, g.dist_AT]
    ring
  · have e : g.sites = insert g.L (insert g.P {g.A,g.M,g.T}) := by
      ext; simp [sites]; tauto
    rw [e]
    refine @bonus_insert _ g.A g.M g.L (by simp) (by simp) ?_
    rw [← e, show insert g.P {g.A,g.M,g.T} = ({g.A,g.M,g.P,g.T} : Finset Plane) by
          ext; simp; tauto, g.core_width, g.sites_width, width_triangle, perim3,
        dist_comm g.T g.A, dist_comm g.M g.L, g.dist_LM]
    ring

end Stage

end Consecutive.Price
