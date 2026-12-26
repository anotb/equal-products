module

public import Runs.RankMoving

/-! Small tag ranks and certificate transfer for the original grid of two
coordinates. These statements include every reduction of the integral data. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank.Moving

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open Consecutive.Decode Consecutive.Label
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Witt
open MvPolynomial NumberField Filter
open Real (exp)

variable {P : ProbeParameters} {σ K : Type} [Field K] [Fintype σ] [Fintype P.Target]
  {j J a b d T : ℕ} {Ns : ℝ} {x : P.I × P.Target → σ → ℤ}
  {f : MvPolynomial σ ℤ} {I : Bool → Finset (σ →₀ ℕ)}

def dims {X Y : MvPolynomial σ ℤ} {S : Finset σ}
    (hx : X.vars ⊆ S) (hy : Y.vars ⊆ S) (hd : S.card ≤ d)
    (hu : Uniform P.Target P.σ.n J a b d P.σ.B Ns) :
    IntegralDims P σ
      (columns K j J x (grid (a := a) (b := b) X Y)) a b d Ns := by
  let h := Int.castRingHom K
  let v := (grid (a := a) (b := b) (MvPolynomial.map h X) (MvPolynomial.map h Y))
  let y i t := h ∘ x (i,t)
  let w := allTags P j J v y
  refine ⟨w,fun _ => 1,⟨j,y,v,Family.powers
    ((vars_map ..).trans hx) ((vars_map ..).trans hy) hd,hu,rfl⟩,?_⟩
  have hc : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = h := Subsingleton.elim ..
  rw [columns,allTags_map]
  have hw : (fun u : Box a b => MvPolynomial.map (algebraMap (𝓞 K) K)
      (MvPolynomial.map (Int.castRingHom (𝓞 K)) (grid X Y u))) = v := by
    simp only [MvPolynomial.map_map,hc]
    exact map_grid ..
  rw [hw]
  have hy' : (fun i t => (algebraMap (𝓞 K) K) ∘ Int.castRingHom (𝓞 K) ∘ x (i,t)) = y := by
    funext i t s
    exact DFunLike.congr_fun hc (x (i,t) s)
  rw [hy']
  funext i t
  ext
  simp [rowScale,w]

theorem small [Nonempty P.Target] {A : Finset (Helpers P)} {k l : ℕ}
    (K : Type) [Field K] (x : P.I × P.Target → σ → ℤ)
    (u v : σ) (hn : k*l = Fintype.card P.Target) (hJ : J+1 ≤ 2*(j+1))
    (hA : (A.card : ℝ) ≤ exp (101*P.X)) :
    SmallTags (columns K j J x (grid (a := k*(j+1)) (b := l*(j+1)) (X u) (X v)))
      ((Fintype.card P.Target:ℝ)*(j/12+1:ℕ)^2) A := by
  classical
  refine IntegralDims.small (dims (S := {u,v}) (X := X u) (Y := X v)
    (by rw [vars_X]; simp) (by rw [vars_X]; simp) ?_ (Uniform.pair hn hJ)) hA
  exact (Finset.card_insert_le u {v}).trans (by simp)

variable [DecidableEq σ] [DecidableEq P.Target] [NeZero P.s]
  {Axis : Type} [Fintype Axis] {z : P.I × P.Target → Axis → 𝓞 K}

omit [Fintype σ] [Fintype P.Target] [Fintype Axis] in
theorem certified (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p)),
    SimCert (fun i t => φ (z i t))
      (fun i => Decode.probe J I
        (fun a => MvPolynomial.map (Int.castRingHom _) (IntegerProbe.factor f T J a))
        (fun s => (x i s : ZMod p)))
      false (Prod.mk P.star)
      (P.σ.Cstar*T*(p:ℝ)^(P.s-1)) (P.σ.rho*T*(p:ℝ)^(P.s-1))) :
    Certified T (ordinary K J T I f x) z := by
  filter_upwards [h] with p h
  intro inst φ
  have he : (W.base.comp φ).comp (Int.castRingHom _) = Int.castRingHom (ZMod p) :=
    Subsingleton.elim ..
  have mapeq (i : P.I × P.Target) (a : Bool) :
      rowsMap (ordinary K J T I f x) (W.base.comp φ) i a =
      Decode.probe J I
        (fun a => MvPolynomial.map (Int.castRingHom _) (IntegerProbe.factor f T J a))
        (fun s => (x i s : ZMod p)) a := by
    change ((Decode.probe J I (IntegerProbe.factor f T J) (x i) a).map
      ((W.base.comp φ).comp (Int.castRingHom _))) = _
    rw [he,map_probe]
    rfl
  rw [funext fun i => funext fun a => mapeq i a]
  exact h φ

end Consecutive.Rank.Moving
