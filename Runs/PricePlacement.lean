module

public import Runs.PriceStage
public import Runs.PriceStack

/-! The three placements and the common tensor layouts for the midpoint test. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Flat.Cap Geometry

structure Placement where
  A : Plane
  L : Plane
  M : Plane
  P : Plane
  T : Plane

namespace Placement

variable (p : Placement)

def sites : Finset Plane := {p.A,p.L,p.M,p.P,p.T}

def evals : Finset Plane := {p.L,p.M,p.P,p.T}

def ref (x y z u v : ℝ) : ℝ :=
  dist p.A p.L * x + dist p.L p.M * y + dist p.M p.T * z +
    width p.evals * u + dist p.A p.T * v

abbrev Body (A D V B R : Type) := (A × D × V × V × B) × R

abbrev Raw (I C A D V B R : Type) := Space I C (Body A D V B R)

abbrev Output (I C A D V B R F : Type) := Raw I C A D V B R × F × F

def body (A D V B R : Type) : Layout Plane (Body A D V B R) :=
  ((Layout.atom p.A A).prod ((Layout.atom p.L D).prod ((Layout.atom p.L V).prod
      ((Layout.atom p.P V).prod (Layout.atom p.T B))))).prod (Layout.atom p.T R)

def raw (I C A D V B R : Type) : Layout Plane (Raw I C A D V B R) :=
  scene I C p.M (p.body A D V B R)

def output (I C A D V B R F : Type) : Layout Plane (Output I C A D V B R F) :=
  (p.raw I C A D V B R).prod (Layout.wire p.A p.T F)

theorem supp_body (A D V B R : Type) : (p.body A D V B R).supp ⊆ p.sites := by
  unfold body
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp [sites]

theorem supp_raw (I C A D V B R : Type) : (p.raw I C A D V B R).supp ⊆ p.sites :=
  supp_scene I C (by simp [sites]) (p.supp_body A D V B R)

theorem supp_output (I C A D V B R F : Type) :
    (p.output I C A D V B R F).supp ⊆ p.sites := by
  refine (Layout.supp_prod ..).trans (Set.union_subset (p.supp_raw ..) ?_)
  refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_) <;>
    refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_) <;> simp [sites]

end Placement

namespace Stage

variable (g : Stage)

def base : Placement := ⟨g.A, g.L, g.M, g.P, g.T⟩

def first : Placement := ⟨g.L, g.L, g.M, g.L, g.M⟩

def second : Placement :=
  ⟨pt (-2) (-g.t), g.L, g.M, pt (g.a + 2*g.G) (-g.t), pt (g.a + 2*g.G) (-g.t)⟩

theorem first_sites : g.first.sites = {g.L,g.M} := by
  ext
  simp [Placement.sites, first]

theorem first_eval : g.first.evals = {g.L,g.M} := by
  ext
  simp [Placement.evals, first]

theorem first_width : width g.first.sites = g.a :=
  (congrArg width g.first_sites).trans ((width_pair ..).trans g.dist_LM)

theorem first_eval_width : width g.first.evals = g.a :=
  (congrArg width g.first_eval).trans ((width_pair ..).trans g.dist_LM)

theorem first_ref (x y z u v : ℝ) :
    g.first.ref x y z u v = g.a * (y + u + v) := by
  rw [Placement.ref, first_eval_width]
  simp only [first, dist_self, g.dist_LM]
  ring

end Stage

end Consecutive.Price
