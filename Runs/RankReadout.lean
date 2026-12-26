module

public import Runs.RankGrid
public import Runs.PriceReadout

/-!
# Simultaneous tag estimates for the residue readout

All labels use the same polynomial vector. The target can be padded
to the helper order. The two tests use the very same reader, since
only the tag matrix is zeroed outside the target order window.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField
open Real (exp)

variable {P : ProbeParameters} {σ K F U : Type} {J j a b d : ℕ}
    [Field K] [Field F] {Ns : ℝ}

def allTags (P : ProbeParameters) {L : Type} [CommRing L] (j J : ℕ)
    (w : U → MvPolynomial σ L) (x : P.I → P.Target → σ → L) :
    Tags P (Mon σ J) U L :=
  fun i => if i = P.star then
    keepOrders (fun o => o.val.degree ≤ j) (tags J w (x i))
    else tags J w (x i)

theorem allTags_map (φ : 𝓞 K →+* F) (j J : ℕ)
    (w : U → MvPolynomial σ (𝓞 K)) (x : P.I → P.Target → σ → 𝓞 K) :
    tagsMap (allTags P j J w x) φ =
      allTags P j J (fun v => MvPolynomial.map φ (w v)) (fun i t => φ ∘ x i t) := by
  unfold tagsMap
  funext i
  by_cases hi : i = P.star
  · simp only [allTags, ite_eq_left hi]
    rw [map_keep,map_tags]
  · simp only [allTags, ite_eq_right hi]
    exact map_tags ..

variable [Finite σ] [Fintype U] [Fintype P.Target]

/-- At the residue prime, an arbitrary linear change of the two
evaluation vectors is allowed, even if singular. -/
structure ReadoutDims (P : ProbeParameters) [Fintype P.Target] (σ : Type)
    (W : Tags P (Mon σ J) U F) (a b d : ℕ) (Ns : ℝ) where
  j : ℕ
  x : P.I → P.Target → σ → F
  w : U → MvPolynomial σ F
  family : Family w a b d
  dims : Uniform P.Target P.σ.n J a b d P.σ.B Ns
  eq : W = allTags P j J w x

variable {W : Tags P (Mon σ J) U F}

theorem ReadoutDims.target (D : ReadoutDims P σ W a b d Ns) :
    TagBound (W P.star) P.σ.n P.σ.B Ns := by
  have h := D.family.bound (D.dims P.Target (count_target (N := P.Target)
    (show 0 ≤ P.σ.B by unfold OAI.NumberTheory.ABC.Scale.B; positivity) P.σ.n)) (D.x P.star)
  rw [D.eq, allTags, ite_eq_left rfl]
  exact h.keep _

theorem ReadoutDims.helpers (D : ReadoutDims P σ W a b d Ns)
    (A : Finset (Helpers P)) (hA : (A.card : ℝ) ≤ exp (101*P.X)) :
    TagBound (chosen A (fun i : Helpers P => W i.val)) P.σ.n P.σ.B Ns := by
  have h := D.family.bound (D.dims (↥A × P.Target)
    (count_chosen (N := P.Target) (n := P.σ.n) (B := P.σ.B)
      (by unfold OAI.NumberTheory.ABC.Scale.B; positivity) hA))
    (chosen A (fun i : Helpers P => D.x i.val))
  have he : (fun i : Helpers P => W i.val) =
      fun i => tags J D.w (D.x i.val) := by
    funext i
    rw [congrFun D.eq i.val, allTags, ite_eq_right i.property]
  rw [he]
  exact h

def ReadoutDims.reduce {w : U → MvPolynomial σ (𝓞 K)}
    (x : P.I → P.Target → σ → 𝓞 K) (φ : 𝓞 K →+* F)
    (D : Uniform P.Target P.σ.n J a b d P.σ.B Ns)
    (hf : Family (fun v => MvPolynomial.map φ (w v)) a b d) :
    ReadoutDims P σ (tagsMap (allTags P j J w x) φ) a b d Ns :=
  ⟨j,fun i t => φ ∘ x i t,_,hf,D,allTags_map ..⟩

end Consecutive.Rank
