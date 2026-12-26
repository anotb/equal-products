module

public import Runs.TransportFamily
public import Runs.DecodeRestore
public import OAI.NumberTheory.ABC.Assembly.Plan
public import OAI.NumberTheory.ABC.Polar
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.MatchedScales
import all OAI.NumberTheory.ABC.Assembly.Decode

/-!
# The two mask alphabets, the shared projection, and the common reader

The same horizontal family serves as a matrix transport system and
as a simultaneous reader. One output tuple of masks chooses the reader,
without using a label. The common-column split is valid after restricting
to any finite family of labels.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Transport (discrepancy Box)
open OAI.NumberTheory.ABC.Witt (W)

open OAI.NumberTheory.ABC Consecutive.Decode

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T q p : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K] {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}

namespace Buffered

variable (b : Buffered P L T Q.onInt y)

section
variable [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p))

def left (x : Box P.s b.start) : Matrix (Q p).V (Q p).B (ZMod p) :=
  (Q p).F (Unitriangular.map φ (castMask K x.val))

def right (v : P.I → P.Target × Fin P.σ.n → 𝓞 K)
    (i : P.I) (t : P.Target) (j : Fin P.σ.n) (x : Box P.s b.hub) :
    Matrix (Q p).V (Q p).B (ZMod p) :=
  (Q p).F (Unitriangular.map φ (castMask K x.val * central P.s (v i (t,j))))

theorem project_left (x : Box P.s b.start) :
    (Q p).π * b.left φ x = 1 :=
  (Q p).left_inv _

theorem project_right (v : P.I → P.Target × Fin P.σ.n → 𝓞 K)
    (i : P.I) (t : P.Target) (j : Fin P.σ.n) (x : Box P.s b.hub) :
    (Q p).π * b.right φ v i t j x = 1 :=
  (Q p).left_inv _

end

variable {b}

theorem Family.split_sections [CharZero K] (A : b.Family v)
    {I : Type} [Finite I] (a : I → P.I) (t : I → P.Target) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p)),
      Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B
        (fun i j => discrepancy (b.left φ ∘ b.minus) (b.right φ v (a i) (t i) j ∘ b.plus)
          ((A.total (a i) (t i,j)).map (W.base.comp φ))) :=
  A.split a t

variable {Axis Alt R C : Type} [Fintype Axis] [Fintype R] [Fintype C] [DecidableEq C]
    [Fintype P.Target] [DecidableEq P.Target]

/-- The sign-polarization estimate gives the same decoder at every
admissible residue reduction of every probe list. -/
theorem read (b : Buffered P L T Q.onInt y)
    {M : Fin P.σ.n → Axis → ℤ} (mom : Polar.Moments M)
    (a : Assembly.Fits P.σ T q)
    (grid : ∀ (p : ℕ) [Fact p.Prime], GridReader (Q p) P.σ.a q)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p))
      (S : P.I × P.Target → Alt → Matrix R C (ZMod p)) (first : Alt),
      SimCert (fun i x => φ (z i x)) S first (Prod.mk P.star)
        (P.σ.Cstar * T * (p : ℝ)^(P.s-1)) (P.σ.rho * T * (p : ℝ)^(P.s-1)) →
      ∃ D : (Fin P.σ.n → Box P.s b.hub) →
          Matrix ((Fin P.σ.n → (Q p).B) × R) ((Fin P.σ.n → (Q p).V) × R) (ZMod p),
        (∀ e i t l, Cost.Restore.Robust P.σ.beta (D e) (Q p).π
          (fun j => b.right φ v i t j (e j)) (S (i,t) first - S (i,t) l) 0) ∧
        ∀ e t, Cost.Restore.Robust P.σ.beta (D e) (Q p).π
          (fun j => b.right φ v P.star t j (e j))
          (S (P.star,t) first) (S (P.star,t) first) := by
  let _ : NeZero P.σ.n := ⟨P.σ.n_pos.ne'⟩
  filter_upwards [Polar.polar (s := P.s) mom (NeZero.pos _) a.two_le_q] with p hp
  intro inst φ S first cert
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  have packed := grid p pol (by positivity) (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Assembly.degree a) (by positivity))
    (mul_le_mul_of_nonneg_right (Assembly.radius P.s_hi a) (by positivity)) cert
  let mask (e : Fin P.σ.n → Box P.s b.hub) (j : Fin P.σ.n) :=
    Unitriangular.map φ (castMask K (e j).val)
  choose D hd ht using fun e => packed (mask e)
  refine ⟨D, ?_, ?_⟩
  · intro e i t l
    simpa only [right, packetCenter, mask, map_mul, map_central, expr, map_sum,
      map_intCast] using hd e (i,t) l
  · intro e t
    simpa only [right, packetCenter, mask, map_mul, map_central, expr, map_sum,
      map_intCast] using ht e t

end Buffered
end Consecutive.IntegerProxy.PrimeTransport
