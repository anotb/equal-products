module

public import Runs.PriceCore
public import Runs.PriceMidpoint

/-! The unexpanded test at the second placement. The decoder sees
neither of the two evaluation registers. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

variable {K X R F W : Type} [Field K] [Finite X] [Fintype R] [Finite F] [Fintype W]
variable {P : UpperPrice K} {L : Layout Plane X} {A T : Plane}

theorem cheap_act {f : X × R → F → W → K} {g : X × R → F → W → R → K}
    {U : X × R → K} {c : ℝ}
    (hu : P.Cheap (L.prod (.atom T R)) U c)
    (hf : (L.prod (.atom T R)).At A f)
    (hg : (L.prod (.atom T R)).At T g) :
    P.Cheap ((L.prod (.atom T R)).prod (.wire A T F)) (act f g U)
      (c + dist A T * log (Nat.card W)) := by
  classical
  refine (hu.tmul (P.wire A T W)).of_pull_contract
    ((Layout.wire A T W).prod (.atom T R))
    (fun ((((x,_),_), (w,w'),h)) => ((x,h),w,w'))
    (fun (((x,b,b'), (w,w'),h)) => f x b w * g x b' w' h) ?_ (Layout.Pure.mul ?_ ?_) ?_
  · intro a i j e
    exact ⟨⟨e.1.1.1, e.2.2⟩,e.2.1⟩
  · apply Layout.At.pure (s := A)
    intro i j e
    exact congr (congr (hf _ _ e.1.1) (e.1.2.1 rfl)) (e.2.1.1 rfl)
  · apply Layout.At.pure (s := T)
    intro i j e
    exact congr (congr (congr (hg _ _ e.1.1) (e.1.2.2 rfl)) (e.2.1.2 rfl)) (e.2.2 rfl)
  · rintro ⟨⟨x,r⟩,b,b'⟩
    simp only [act, Fintype.sum_prod_type, tmul_apply, wire]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_eq_single w]
    · simp only [ite_true]
      exact Finset.sum_congr rfl (fun h _ => by ring)
    · intro y _ hy
      simp [hy.symm]
    · simp

namespace Placement

variable {I C A D V B : Type}
  [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B]

theorem run_cheap (p : Placement) (f : A → F → W → K) (g : B → R → F → W → R → K)
    {U : Raw I C A D V B R → K} {c : ℝ} (hu : P.Cheap (p.raw I C A D V B R) U c) :
    P.Cheap (p.output I C A D V B R F) (runTest (inlet f) (outlet g) U)
      (c + dist p.A p.T * log (Nat.card W)) :=
  unpack_output (cheap_act (pack_cheap hu) (p.inlet_at f) (p.outlet_at g))

end Placement

namespace Stage

open Placement

variable (g : Stage)
variable {I C A D V B : Type}
  [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B]

/-- Two rank estimates at the collapsed placement suffice.
The other endpoint is charged using the explicit wire test on each
raw stack. The test returned here plugs directly into activation. -/
theorem two_tests {w : ℝ} {n : ℕ}
    (mid : P.HasMid w n) (hw : g.a ≤ w)
    (hn : Nat.card (Output I C A D V B R F) ≤ n)
    {U Z : Raw I C A D V B R → K} (f : A → F → W → K) (d : B → R → F → W → R → K)
    {x y z b u h σ : ℝ}
    (hu : P.Cheap (g.second.raw I C A D V B R) U (g.second.ref x y z b 0 + h))
    (hz : P.Cheap (g.second.raw I C A D V B R) Z (g.second.ref x y z b 0 + h))
    (hU : P.Cheap (g.first.output I C A D V B R F) (runTest (inlet f) (outlet d) U)
      (g.first.ref x y z b (log (Nat.card F)) - 25*u))
    (hZ : P.Cheap (g.first.output I C A D V B R F)
      (runTest (inlet f) (outlet d) Z - tmul Z (wire F K))
      (g.first.ref x y z b (log (Nat.card F)) - 25*u))
    (hu0 : 0 ≤ u) (hw0 : 0 ≤ Flat.width g.second.sites)
    (haspect : log (Nat.card W) ≤ log (Nat.card F) + σ)
    (hwire : (2 + g.a + 2*g.G) * σ ≤ 20*u)
    (hcost : h + Flat.width g.second.sites * log 2 + g.a * log 2 ≤ 3*u) :
    HasTest P g.A g.T F W (g.base.packed I C A D V B R) (pack U) (pack Z)
      (g.base.ref x y z b (log (Nat.card F)) - u) := by
  have cap : g.second.ref x y z b 0 + h + dist g.second.A g.second.T * log (Nat.card W) ≤
      g.second.ref x y z b (log (Nat.card F)) + 20*u + h := by
    rw [← g.dist_second_AT] at hwire
    unfold Placement.ref
    linarith only [mul_le_mul_of_nonneg_left haspect
      (dist_nonneg (x := g.second.A) (y := g.second.T)), hwire]
  have h0 := mul_nonneg hw0 (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  have ctrl := (g.second.run_cheap f d hu).mono cap
  have off := (g.second.run_cheap f d hz).mono cap
  have idc := hz.tmul (P.wire g.second.A g.second.T F)
  have hz' := off.sub idc (show g.second.sites.Nonempty by unfold Placement.sites; simp)
    (g.second.supp_output I C A D V B R F)
  refine Placement.has_test (p := g.base) (g.base.inlet_at f) (g.base.outlet_at d)
    (g.cheap_error mid hw hn hU (ctrl.mono ?_) hcost)
    (g.cheap_error mid hw hn hZ (hz'.mono ?_) hcost)
  · linarith only [h0]
  · rw [← add_assoc _ h (Flat.width _ * _), add_le_add_iff_right]
    apply max_le
    · exact le_rfl
    · unfold Placement.ref
      linarith only [hu0]

end Stage

end Consecutive.Price
