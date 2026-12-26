module

public import Runs.GammaSimulation
public import Runs.RealizeDegree

@[expose] public section

/-! Simultaneous translated digit labels. All translates use the same
chosen local points and the same common field. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.Realize Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d s N L J : ℕ} {χ A H V B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}

theorem simulation_lifts (J : ℕ)
    (hS : SimulationSet S χ A H V B par.x par.D d N s)
    (hp : Admissible par) (hu : ∀ i, |δ i| ≤ (par.k : ℤ))
    (hc : par.B₀ = clearing d N) (hk : 4 * par.k + 1 ≤ N)
    (hn : par.n ≤ N) (hL : L * par.Bx ≤ N) (hv : 3 * (par.k : ℝ) + 1 ≤ V) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (G : Groups K S d s),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ G.x = (par.x : ℤ) ∧
      Nonempty G.Helpers ∧ Fintype.card G.Helpers ≤ S.card * d ∧
      Nonempty (∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B) := by
  obtain ⟨K, fld, nf, G, huK, hx, localData, ne, card⟩ := simulation_groups hS
  refine ⟨K, fld, nf, G, huK, hx, ne, card, ⟨fun p i => Classical.choice ?_⟩⟩
  exact exists_lift (localData p) hx hp (hu i) (hS.primes p.val p.property).2.2.2.1
    hc hk hn hL hv

namespace Groups

variable {K : Type} [Field K] (G : Groups K S d s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B)
    (T : ι → Slot len → ℤ)

/-- The unscaled polynomial of each slot, before specialization at a helper root. -/
def polynomials (p : S) (i : ι) : Slot len → ℤ[X] := (lifts p i).label (T i)

theorem polynomials_degree (p : S) (i : ι) (a : Slot len) :
    (G.polynomials lifts T p i a).natDegree ≤ d := (lifts p i).degree_le a

theorem polynomials_congr (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (p : S) (i : ι) (a : Slot len) :
    (p.val : ℤ) ^ (2*s) ∣ (G.polynomials lifts T p i a).eval G.x - T i a := by
  rw [hx]
  exact (lifts p i).divisible (ht i) a

variable [NumberField K]

/-- A common projective scale multiplies every slot, including the constant slots. -/
theorem labels_factored (j : G.Helpers) (i : ι) (a : Slot len) :
    G.labels T (G.polynomials lifts T) (some j,i) a =
      G.scale j * atRoot (G.polynomials lifts T j.1 i a) (G.root j) := rfl

theorem polynomials_encoded (hn : ∀ e, 0 < len e) (j : G.Helpers) (i : ι) :
    Encoded par.k par.l par.b par.n par.m par.B₀ par.Bx par.Bθ
      (fun a => atRoot (G.polynomials lifts T j.1 i a) (G.root j)) :=
  (lifts j.1 i).label_encoded hn (G.root_eq j)

end Groups

end Consecutive.Gamma
