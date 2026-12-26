module

public import Runs.PriceConclusion
public import Runs.TransportAdequate
public import Runs.TransportSigning

/-! The eventual arithmetic obstruction. Prime selection, coordinate
encoding, and the masked transport are fixed before the ordinary
degree T increases. The rank, residue and dimension limits are then
taken within each fixed T. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.Transcendence.PolyAction Filter
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open scoped Classical

namespace Readout

variable {P : ProbeParameters} {K Axis : Type} [Field K] [NumberField K]
  [Fintype Axis] [Finite P.I] [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target]

/-- All data visible to the price argument at degree T. The two
dimension types J,Y are the independent labels and auxiliary
columns visible in the lower bound. C,F are the interpolation sizes
used in the upper bound. -/
structure Plan (P : ProbeParameters) [Fintype P.Target] [DecidableEq P.Target]
    (T : ℕ) (z : P.I × P.Target → Axis → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) (primes : Finset ℕ) (i j k : ℕ) where
  vars : Type
  [finiteVars : Finite vars]
  [decVars : DecidableEq vars]
  U : Type
  H : Type
  [fu : Fintype U]
  [fh : Fintype H]
  order : ℕ
  W : Tags P (Mon vars order) U (𝓞 K)
  S : Rows P H (Mon vars order) (𝓞 K)
  cert : Certified T S z
  a : ℕ
  b : ℕ
  u : ℕ
  J : Type
  Y : Type
  C : Type
  F : Type
  [fj : Fintype J]
  [nj : Nonempty J]
  [fy : Finite Y]
  [ny : Nonempty Y]
  [fc : Fintype C]
  [nc : Nonempty C]
  [ff : Fintype F]
  [nf : Nonempty F]
  dims : Rank.IntegralDims P vars W a b u (Nat.card (P.Target × J))
  Q : Label.Supply C F U H K
  read : Label.Accept W S Q J Y
  c : ℝ
  f : ℝ
  hc : log (Nat.card C) ≤ log (Nat.card (P.Target × J)) + c
  hf : log (Nat.card F) ≤ log (Nat.card Y) + f
  hfee : Label.fee (Numeric.scene P.σ) c f ≤ P.σ.n
  matchCols : Matches P T E primes W S
  x : ℝ
  d : ℤ
  bud : Entries T W S x d
  orders : Nat.card (Mon vars order) ≤ T ^ i
  tags : Nat.card U ≤ T ^ j
  rows : Nat.card H ≤ T ^ k

attribute [instance] Plan.finiteVars Plan.decVars Plan.fu Plan.fh Plan.fj Plan.nj Plan.fy Plan.ny
  Plan.fc Plan.nc Plan.ff Plan.nf

omit [NumberField K] [Fintype Axis] [Finite P.I] [Fintype P.Target] [Nonempty P.Target] in
theorem change_decision {O H : Type} [Fintype O] [Fintype H]
    {T : ℕ} {S : Rows P H O (𝓞 K)} {z : P.I × P.Target → Axis → 𝓞 K}
    {e e' : DecidableEq O}
    (h : @Certified P K _ O H e _ _ Axis T S z) :
    @Certified P K _ O H e' _ _ Axis T S z := by
  cases Subsingleton.elim e e'
  exact h

theorem eventual_obstruction (A : Signing P Axis) (z : P.I × P.Target → Axis → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) (i₀ : Helpers P)
    (network : ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : PrimeTransport.Readers P T (A.encode z) E, Fintype.card r.b.D ≤ T ^ e)
    {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    (mass : ∀ᶠ T : ℕ in atTop,
      exp (500 * P.X) * weight P T ≤ (P.prec T : ℝ) * ∑ p ∈ primes, log p)
    (i j k : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty (Plan P T z E primes i j k) := by
  obtain ⟨e, he⟩ := network
  filter_upwards [he, mass, adequate P (v := A.encode z) (E := E) e i j k]
    with T hr hmass had
  obtain ⟨r, hsize⟩ := hr
  constructor
  intro q
  have hts := had r hsize q.orders q.tags q.rows
  exact incompatible r q.W q.S A.moments z (fun _ _ _ => rfl) (change_decision q.cert) i₀ q.dims q.Q
    q.read q.hc q.hf q.hfee hp hmass q.matchCols q.bud hts

end Readout

end Consecutive.Price
