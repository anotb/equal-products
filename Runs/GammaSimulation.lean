module

public import Runs.GammaAssembly
public import Runs.FibrePack
public import Runs.FlatCommon

@[expose] public section

/-! From a simulation set to the common field and the finite family of
groups. The same local choices work for all translated binomial labels. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

variable {S : Finset ℕ} {d s N x D : ℕ} {χ A H V B : ℝ}

theorem simulation_primes (hS : SimulationSet S χ A H V B x D d N s) :
    ∀ p : S, Fact p.val.Prime := fun p => ⟨(hS.primes p.val p.property).1⟩

theorem simulation_groups [∀ p : S, Fact p.val.Prime]
    (hS : SimulationSet S χ A H V B x D d N s) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (G : Groups K S d s),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ G.x = (x : ℤ) ∧
      (∀ p : S, LocalData p.val d N s G.x (G.c p) (G.u p) (G.k p) (G.z p) V B) ∧
      Nonempty G.Helpers ∧ Fintype.card G.Helpers ≤ S.card * d := by
  classical
  choose a u k z h using fun p : S => hS.local_data p.val p.property
  obtain ⟨ℓ,hℓ⟩ := hS.nonempty
  let p : S := ⟨ℓ,hℓ⟩
  have hd := (h p).place.degree_pos
  obtain ⟨K, fld, nf, hneg, hspl, _, hne, _⟩ :=
    common_groups (ℓ := fun p : S => p.val) (a := a) (r := u) (t := k) (z := z)
      hd (fun p => (h p).place)
  let G : Groups K S d s := ⟨x, a, u, k, z, fun p => (h p).place, hspl⟩
  obtain ⟨φ,hφ⟩ := hne p
  exact ⟨K, fld, nf, G, hneg, rfl, h, ⟨⟨p, φ, hφ⟩⟩, G.card_helpers⟩

theorem simulation_window {ε c : ℝ} (χ : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ (P : ProbeParameters), P.X = χ → c * k * log k ≤ P.H →
      ∀ {S : Finset ℕ} {V B : ℝ} {x D N s : ℕ},
      SimulationSet S χ A P.H V B x D (fibreDegree ε k) N s →
      let d := fibreDegree ε k
      let W := ⌈2 * A * P.H⌉₊
      Network.Window P d W ∧ (∀ p : S, exp (4 * P.X) * d ≤ p.val) ∧
        (∀ p : S, p.val ≤ W) := by
  filter_upwards [Network.eventually_window χ hε hε' hA hc] with k hk
  intro P hχ hH S V B x D N s hS d W
  obtain ⟨win, hw⟩ := hk P hχ hH
  have bounds (p : S) := hw p.val (hS.primes p.val p.property).2.1
    (hS.primes p.val p.property).2.2.1
  exact ⟨win, fun p => (bounds p).1, fun p => (bounds p).2⟩

end Consecutive.Gamma
