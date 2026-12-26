module

public import Runs.LabelPrices
public import Runs.PriceIntegral
public import OAI.NumberTheory.ABC.Transport.EvenFibers
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-! Passing the geometric bounds to the integral tensor format. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Integral Consecutive.Rank
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {A D B I N O V R K J U C F S : Type} [Field K] [CommRing S] {n : ℕ}

/-- Balanced masks remain balanced under the product of channels.
Adapted from OpenAI ABC.Cost.StackBoundApply. -/
theorem balanced [Fintype D] [Fintype A] [Nonempty D] {m : D → A}
    (h : Transport.EvenFibers m) :
    StackBound.Balanced (fun x : Channels n D => m ∘ x) := by
  obtain ⟨e,he⟩ := h.exists_prod
  exact ⟨Channels n (Fin (Fintype.card D / Fintype.card A)), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

theorem joint_left [Fintype D] [DecidableEq D]
    (φ : S →+* K) (hinj : Function.Injective φ) (M : Fin n → Matrix D D S)
    (hdet : ∀ j, (M j).det ≠ 0) :
    StackBound.HasLeftInv (piKronecker (fun j => (M j).map φ)) := by
  have hinv : IsUnit (piKronecker (fun j => (M j).map φ)) := by
    apply isUnit_piKronecker
    intro j
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (φ.mapMatrix (M j)).det ≠ 0
    rw [← RingHom.map_det, ← map_zero φ]
    exact hinj.ne (hdet j)
  obtain ⟨p,hp⟩ := IsUnit.exists_left_inv hinv
  refine ⟨p,?_⟩
  rw [hp]
  ext i j
  simp only [Matrix.one_apply]
  split <;> simp_all only

variable [Fintype C] [Nonempty C] [Fintype F] [Nonempty F]
  [Fintype A] [Nonempty A] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype B] [Nonempty B] [Finite I] [DecidableEq I] [Fintype N] [Nonempty N]
  [Fintype O] [Fintype V] [Fintype R]
  [Fintype J] [Nonempty J] [Finite U] [Nonempty U]

theorem integral_bounds (φ : S →+* K) (hinj : Function.Injective φ)
    (H : ColdPrice K) (g : Stage)
    (W W₀ : Supply C F V R K)
    (mask : D → A) (out : D → B)
    (M : I → N → Fin n → Matrix D D S) (M₀ : N → Fin n → Matrix D D S)
    (z : I → Probe N O V R S) (z₀ : Probe N O V R S)
    {χ c f : ℝ}
    (hG : 0 < g.G) (ht : g.t ^ 2 ≤ 1) (hχ : 0 ≤ χ)
    (hA : log (Nat.card (Channels n A)) ≤ χ)
    (hB : log (Nat.card (Channels n B)) ≤ g.G/2 * χ)
    (hc : log (Nat.card C) ≤ log (Nat.card (N × J)) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card U) + f)
    (hm : Transport.EvenFibers mask) (ho : Transport.EvenFibers out)
    (he : ∀ i u j, (M i u j).det ≠ 0)
    (he₀ : ∀ u j, (M₀ u j).det ≠ 0)
    (hz : ∀ i, W.spans (probeMap φ (z i))) (hz₀ : W₀.spans (probeMap φ z₀))
    (hs : ∀ i, ∃ L : Reader N J U O V R K, L.good (probeMap φ (z i)))
    (hs₀ : ∃ L : Reader N J U O V R K, L.good (probeMap φ z₀)) :
    Five H g (fun i => φ ∘ block mask out (M i) (z i))
        (φ ∘ block mask out M₀ z₀) (N × J) U χ (fee g c f) := by
  simp only [block_map]
  exact bounds H g W W₀ (fun x => mask ∘ x) (fun y => out ∘ y)
    (fun i u => piKronecker (fun j => (M i u j).map φ))
    (fun u => piKronecker (fun j => (M₀ u j).map φ))
    (fun i => probeMap φ (z i)) (probeMap φ z₀) hG ht hχ hA hB hc hf
    (balanced hm) (balanced ho)
    (fun i u => joint_left φ hinj _ (he i u)) (fun u => joint_left φ hinj _ (he₀ u))
    hz hz₀ hs hs₀

end Consecutive.Label
