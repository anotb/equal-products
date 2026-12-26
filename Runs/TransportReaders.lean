module

public import Runs.TransportPacket
public import Runs.RankSubset
public import OAI.NumberTheory.ABC.Assembly.Estimates

/-!
# Transport output at a common polynomial degree

The labels and analytic height scale are fixed before choosing T. For
large T the packet degree can be chosen at a matching scale and all list
dimensions are bounded by powers of T. The only further limit is the
certificate characteristic.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Transport (discrepancy Box)
open OAI.NumberTheory.ABC.Witt (W)
open Consecutive.Decode

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T q p : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K] {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

/-- One family supplies the two-stage transport and the grid reader. -/
structure Readers (P : ProbeParameters) (T : ℕ) (v : P.I → P.Target × Fin P.σ.n → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) where
  q : ℕ
  fits : Assembly.Fits P.σ T q
  Q : Families P.s P.s
  shape : Shape P.s P.s
  strong : Q.Strong shape P.σ.a q
  grid (p : ℕ) [Fact p.Prime] : GridReader (Q p) P.σ.a q
  L : ℝ
  y : P.I → P.Target × Fin P.σ.n → ℤ
  b : Buffered P L T Q.onInt y
  A : b.Family v
  cong (i : P.I) (hi : i ≠ P.star) (j : P.Target × Fin P.σ.n) (r s : b.D) :
    E i (P.prec T) (A.total i j r s) (A.total P.star j r s)

namespace Readers

variable (r : Readers P T v E)

/-- Width of a packet controls the full ambient width. -/
theorem aspect (p : ℕ) [Fact p.Prime] :
    log (Nat.card (r.Q p).V) ≤ P.σ.S^5 + log (Nat.card (r.Q p).B) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact FiniteObstruction.packet_aspect P.s_hi (r.strong p)

/-- The exponent can depend on the fixed number of channels, but not on p. -/
theorem growth :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nat.card (Fin P.σ.n → (r.Q p).B) ≤ p ^ e := by
  obtain ⟨e, he⟩ := FiniteObstruction.packet_size r.strong
  refine ⟨e * P.σ.n, ?_⟩
  filter_upwards [he] with p hp
  intro inst
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, pow_mul]
  apply Nat.pow_le_pow_left
  apply le_trans _ hp
  let m := (r.Q p).F (1 : Reduct P.s P.s p)
  calc
    _ = ((r.Q p).π * m).rank := by rw [(r.Q p).left_inv, Matrix.rank_one]
    _ ≤ (r.Q p).π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_le_card_width _

variable [CharZero K] [Finite P.I] [Fintype P.Target]

/-- All finite restrictions are controlled at the same characteristic.
This includes stacking any number of repeated labels from either side. -/
theorem split :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p))
      {I : Type} (a : I → P.I) (t : I → P.Target),
      Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B
        (fun i j => discrepancy (r.b.left φ ∘ r.b.minus)
          (r.b.right φ v (a i) (t i) j ∘ r.b.plus)
          ((r.A.total (a i) (t i,j)).map (W.base.comp φ))) := by
  filter_upwards [r.A.split_sections (I := P.I × P.Target) Prod.fst Prod.snd] with p hp
  intro inst φ I a t
  exact Rank.split_pull (fun i => (a i, t i)) (hp φ)

variable {Axis Alt R C : Type} [Fintype Axis] [Fintype R] [Fintype C] [DecidableEq C]
    [DecidableEq P.Target]

/- The sign-polarization estimate gives the same decoder at every
admissible residue reduction of every probe list. -/
omit [Finite P.I] [CharZero K] in
theorem read
    {M : Fin P.σ.n → Axis → ℤ} (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p))
      (S : P.I × P.Target → Alt → Matrix R C (ZMod p)) (first : Alt),
      SimCert (fun i x => φ (z i x)) S first (Prod.mk P.star)
        (P.σ.Cstar * T * (p : ℝ)^(P.s-1)) (P.σ.rho * T * (p : ℝ)^(P.s-1)) →
      ∃ D : (Fin P.σ.n → Box P.s r.b.hub) →
          Matrix ((Fin P.σ.n → (r.Q p).B) × R) ((Fin P.σ.n → (r.Q p).V) × R) (ZMod p),
        (∀ e i t l, Cost.Restore.Robust P.σ.beta (D e) (r.Q p).π
          (fun j => r.b.right φ v i t j (e j)) (S (i,t) first - S (i,t) l) 0) ∧
        ∀ e t, Cost.Restore.Robust P.σ.beta (D e) (r.Q p).π
          (fun j => r.b.right φ v P.star t j (e j))
          (S (P.star,t) first) (S (P.star,t) first) :=
  r.b.read mom r.fits r.grid z expr

end Readers
end Consecutive.IntegerProxy.PrimeTransport
