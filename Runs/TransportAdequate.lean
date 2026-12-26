module

public import Runs.PriceBudgets
import OAI.NumberTheory.ABC.Transport.EvenFibers

/-!
# Adequacy of the full list and probe layout

The mask alphabets are no larger than the repeated lists indexing them.
This follows from the equal-fibre divisibility, even when those masks
depend on T. The only other variable sizes are the two copies of the
evaluation tag, the ordinary columns and the ordinary rows.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Consecutive.Price Consecutive.Price.Readout
open OAI.NumberTheory.ABC.Transport (Box)
attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {T : ℕ} {K : Type} [Field K]
    {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

theorem Readers.card_full (r : Readers P T v E)
    {O U H : Type} [Finite O] [Finite U] [Finite H]
    {a b c e : ℕ} (ht : Nat.card (Tag (Helpers P)) ≤ T) (hn : Nat.card P.Target ≤ T)
    (hD : Fintype.card r.b.D ≤ T ^ e) (hO : Nat.card O ≤ T ^ a)
    (hU : Nat.card U ≤ T ^ b) (hH : Nat.card H ≤ T ^ c) :
    Nat.card (Full r O U H) ≤ T ^ (2 + 4 * (e * P.σ.n) + a + 2*b + c) := by
  have dm : Nat.card (Box P.s r.b.start) ≤ T ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.le_of_dvd Fintype.card_pos r.b.minus_even.dvd).trans hD
  have dp : Nat.card (Box P.s r.b.hub) ≤ T ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.le_of_dvd Fintype.card_pos r.b.plus_even.dvd).trans hD
  have d : Nat.card r.b.D ≤ T ^ e := by rwa [Nat.card_eq_fintype_card]
  simp only [Full, Rank.Block, Placement.Raw, Placement.Body, Label.Col, Space,
    Rank.Channels, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  calc
    _ ≤ T * ((T * ((T^e)^P.σ.n * T^a)) *
        (((T^e)^P.σ.n * ((T^e)^P.σ.n * (T^b * (T^b * (T^e)^P.σ.n)))) * T^c)) := by
      gcongr
    _ = _ := by ring

theorem adequate (P : ProbeParameters)
    {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} (e a b c : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ (r : Readers P T v E)
      {O U H : Type} [Finite O] [Finite U] [Finite H],
      Fintype.card r.b.D ≤ T ^ e → Nat.card O ≤ T ^ a →
      Nat.card U ≤ T ^ b → Nat.card H ≤ T ^ c →
      Numeric.Adequate P T (Nat.card (Full r O U H)) := by
  filter_upwards [eventually_ge_atTop (Nat.card (Tag (Helpers P))),
    eventually_ge_atTop (Nat.card P.Target),
    Numeric.enough_eventually P (2 + 4 * (e * P.σ.n) + a + 2*b + c)]
    with T ht hn enough
  intro r O U H _ _ _ hd ho hu hh
  exact enough _ (r.card_full ht hn hd ho hu hh)

end Consecutive.IntegerProxy.PrimeTransport
