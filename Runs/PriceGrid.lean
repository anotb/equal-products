module

public import Runs.PriceFee
public import Runs.LabelModels
public import Runs.RankPlan
public import Runs.CRTEntries
public import Runs.TransportLocal

/-! The ordinary two-axis grid simultaneously supplies integral columns,
their geometric readout, and the finite-place matching condition. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial Filter
open scoped Classical

namespace Grid

variable {K σ Z : Type} {P : ProbeParameters} [Field K] [NumberField K]
  [Fintype σ] [DecidableEq σ]
variable {m n j k T : ℕ} {x : P.I × P.Target → σ → ℤ}
  {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}

abbrev points (K : Type) [Field K] (x : P.I × P.Target → σ → ℤ) :=
  fun i t => Int.castRingHom K ∘ x (i,t)

abbrev axes (p : Label.Pair σ Z) (m n j : ℕ) (L : Type) [CommRing L] :
    Label.Box (m*(j+1)) (n*(j+1)) → MvPolynomial σ L :=
  Label.grid (X p.i) (X p.j)

abbrev tags (K : Type) [Field K] (p : Label.Pair σ Z) (m n j k : ℕ)
    (x : P.I × P.Target → σ → ℤ) :=
  Rank.Moving.columns (P := P) K j k x (axes p m n j ℤ)

abbrev rows (K : Type) [Field K] (k T : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (f : MvPolynomial σ ℤ) (x : P.I × P.Target → σ → ℤ) :=
  Rank.Moving.ordinary (P := P) K k T I f x

omit [NumberField K] [DecidableEq σ] [Fintype σ] in
theorem coupled_columns (p : Label.Pair σ Z) :
    Readout.tagsMap (tags K p m n j k x) Readout.coefficient =
      Rank.allTags P j k (axes p m n j K) (points (P := P) K x) := by
  have hr : (Readout.coefficient : 𝓞 K →+* K).comp (Int.castRingHom (𝓞 K)) =
      Int.castRingHom K := Subsingleton.elim ..
  rw [tags, Rank.Moving.columns, Rank.allTags_map]
  have ha : (fun v => MvPolynomial.map Readout.coefficient
      (MvPolynomial.map (Int.castRingHom (𝓞 K)) (axes p m n j ℤ v))) = axes p m n j K := by
    simp only [MvPolynomial.map_map,hr]
    simpa only [axes, map_X] using Rank.map_grid (a := m*(j+1)) (b := n*(j+1))
      (Int.castRingHom K) (X (R := ℤ) p.i) (X p.j)
  rw [ha]
  congr 1

omit [NumberField K] [DecidableEq σ] [Fintype σ] in
theorem coupled_rows (i : P.I × P.Target) (a : Bool) :
    Readout.rowsMap (rows (P := P) K k T I f x) Readout.coefficient i a =
      Decode.probe k I (Decode.multiplier (MvPolynomial.map (Int.castRingHom K) f) T k)
        (points (P := P) K x i.1 i.2) a := by
  have hr : (Readout.coefficient : 𝓞 K →+* K).comp (Int.castRingHom (𝓞 K)) =
      Int.castRingHom K := Subsingleton.elim ..
  change ((Decode.probe k I (IntegerProbe.factor f T k) (x i) a).map
    (Readout.coefficient.comp (Int.castRingHom (𝓞 K)))) = _
  rw [hr, Decode.map_probe]
  have he : (fun t => MvPolynomial.map (Int.castRingHom K) (IntegerProbe.factor f T k t)) =
      Decode.multiplier (MvPolynomial.map (Int.castRingHom K) f) T k := by
    funext t
    cases t <;> simp [IntegerProbe.factor, Decode.multiplier]
  rw [he]

omit [NumberField K] in
theorem coupled (p : Label.Pair σ Z) :
    Label.Coupled (tags K p m n j k x) (rows (P := P) K k T I f x)
      j (points (P := P) K x) (axes p m n j K) I
      (Decode.multiplier (MvPolynomial.map (Int.castRingHom K) f) T k) 1 :=
  Label.coupled_plain (coupled_columns p) (coupled_rows)

end Grid

end Consecutive.Price
