module

public import Runs.LabelPack
public import Runs.PriceSupply
public import Runs.RankReadout

/-! Bridge from Taylor interpolation to integral probes at every helper
and at the distinguished target. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open MvPolynomial NumberField OAI.NumberTheory.Transcendence.PolyAction

variable {K C F U H O σ J Y : Type} {P : ProbeParameters}
  [Field K] [Fintype C] [Fintype F] [Fintype U] [Fintype H]

/-- The same interpolation map works for all helpers and for the target. -/
structure Accept [Fintype O] (W : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (Q : Supply C F U H K) (J Y : Type) : Prop where
  hz : ∀ i, Q.spans (Integral.probeMap coefficient (aux W S i))
  hz₀ : Q.spans (Integral.probeMap coefficient (probe W S P.star false))
  hs : ∀ i, ∃ L : Reader P.Target J Y O U H K,
    L.good (Integral.probeMap coefficient (aux W S i))
  hs₀ : ∃ L : Reader P.Target J Y O U H K,
    L.good (Integral.probeMap coefficient (probe W S P.star false))

variable {j k : ℕ} [Finite σ] {x : P.I → P.Target → σ → K}
  {w : U → MvPolynomial σ K} {W : Tags P (Mon σ k) U (𝓞 K)}
  {S : Rows P H (Mon σ k) (𝓞 K)}

omit [Fintype U] [Fintype H] in
lemma map_target {r : P.Target → H → MvPolynomial σ K}
    (hw : tagsMap W coefficient = Rank.allTags P j k w x)
    (hr : ∀ t, rowsMap S coefficient (P.star,t) false =
      matrixAt k (x P.star t) (r t)) :
    Integral.probeMap coefficient (probe W S P.star false) =
      pad j (jetProbe k (x P.star) w r) := by
  have he := congrFun hw P.star
  rw [Rank.allTags,ite_eq_left rfl] at he
  rw [probe,Integral.map_couple]
  rw [← pad_matrix]
  congr 1
  · exact funext hr

omit [Fintype U] [Fintype H] in
lemma map_aux (i : Helpers P) {r : P.Target → H → MvPolynomial σ K}
    (hw : tagsMap W coefficient = Rank.allTags P j k w x)
    (hr : ∀ t, rowsMap S coefficient (i.val,t) false -
      rowsMap S coefficient (i.val,t) true =
      matrixAt k (x i.val t) (r t)) :
    Integral.probeMap coefficient (aux W S i) = jetProbe k (x i.val) w r := by
  have he := congrFun hw i.val
  rw [Rank.allTags,ite_eq_right i.property] at he
  rw [aux,probe,probe,Integral.couple_sub,Integral.map_couple,← couple_matrix]
  congr 1
  · funext t
    rw [← hr t]
    ext i q
    simp [rowsMap]

theorem accept_of_jets {Q : Supply C F U H K} {q : ℕ}
    {r : P.I → P.Target → H → MvPolynomial σ K}
    (hw : tagsMap W coefficient = Rank.allTags P j k w x)
    (hr₀ : ∀ t, rowsMap S coefficient (P.star,t) false =
      matrixAt k (x P.star t) (r P.star t))
    (hr : ∀ i : Helpers P, ∀ t, rowsMap S coefficient (i.val,t) false -
      rowsMap S coefficient (i.val,t) true = matrixAt k (x i.val t) (r i.val t))
    (ht : ∀ i : Helpers P, Tested Q (Fin q) Y (jetProbe k (x i.val) w (r i.val)))
    (ht₀ : Tested Q (Fin q) Y (jetProbe j (x P.star) w (r P.star)))
    (hj : j ≤ k) :
    Accept W S Q (Fin q) Y := by
  have tgt := map_target hw hr₀
  have aux' (i : Helpers P) := map_aux i hw (hr i)
  have t : Tested Q (Fin q) Y (Integral.probeMap coefficient (probe W S P.star false)) :=
    tgt.symm ▸ ht₀.padded hj
  have a (i : Helpers P) :
      Tested Q (Fin q) Y (Integral.probeMap coefficient (aux W S i)) := by
    rw [aux']
    exact ht i
  exact ⟨fun i => (a i).span,t.span,fun i => (a i).read,t.read⟩

end Consecutive.Label
