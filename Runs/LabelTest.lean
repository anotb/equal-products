module

public import Runs.LabelReadout

/-! Simultaneous tests at the two ordinary cutoffs. The helper differences
and the padded target are paired against one interpolation resource. -/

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

variable {K C F U V H σ Y : Type} {P : ProbeParameters}
  [Field K] [Fintype C] [Fintype F] [Fintype U] [Fintype H]
  {I : Bool → Finset (σ →₀ ℕ)} {j k q : ℕ} [Finite σ]
  {x : P.I → P.Target → σ → K}
  {w : U → MvPolynomial σ K} {W : Tags P (Mon σ k) U (𝓞 K)}
  {S : Rows P H (Mon σ k) (𝓞 K)} {h : Bool → MvPolynomial σ K}
  {G : Matrix H (Decode.Row I) K}

/-- The tag and row scalings need only agree after contraction. -/
def Coupled (W : Tags P (Mon σ k) U (𝓞 K)) (S : Rows P H (Mon σ k) (𝓞 K))
    (j : ℕ) (x : P.I → P.Target → σ → K) (w : U → MvPolynomial σ K)
    (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ K)
    (G : Matrix H (Decode.Row I) K) :=
  ∀ i a, Integral.probeMap coefficient (probe W S i a) =
    couple (Rank.allTags P j k w x i)
      (fun n => G * Decode.probe k I h (x i n) a)

def blockChoice (P : ProbeParameters) (i : P.I) : Bool → K :=
  if i = P.star then pick false else pick false - pick true

def polyRow (P : ProbeParameters) (I : Bool → Finset (σ →₀ ℕ))
    (h : Bool → MvPolynomial σ K) (G : Matrix H (Decode.Row I) K)
    (i : P.I) (_ : P.Target) : H → MvPolynomial σ K :=
  change G (weighted I h (blockChoice P i))

omit [Fintype H] [Fintype U] in
theorem Coupled.target (hC : Coupled W S j x w I h G) :
    Integral.probeMap coefficient (probe W S P.star false) =
      pad j (jetProbe k (x P.star) w (polyRow P I h G P.star)) := by
  rw [hC,Rank.allTags,ite_eq_left rfl,←pad_matrix]
  simp only [polyRow,blockChoice,ite_true,change_matrix,pick_matrix]

omit [Fintype H] [Fintype U] in
theorem Coupled.auxiliary (hC : Coupled W S j x w I h G) (i : Helpers P) :
    Integral.probeMap coefficient (aux W S i) =
      jetProbe k (x i.val) w (polyRow P I h G i.val) := by
  rw [←couple_matrix]
  have he := hC i.val false
  have he' := hC i.val true
  rw [Rank.allTags,ite_eq_right i.property] at he he'
  funext n o v v' r
  rw [aux]
  change coefficient ((probe W S i.val false - probe W S i.val true) n o v v' r) = _
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,map_sub]
  change Integral.probeMap coefficient (probe W S i.val false) n o v v' r -
    Integral.probeMap coefficient (probe W S i.val true) n o v v' r = _
  rw [he,he']
  simp only [polyRow,blockChoice,ite_eq_right i.property,change_matrix,
    diff_matrix,Matrix.mul_sub,couple,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem Coupled.accept {Q : Supply C F U H K} (hC : Coupled W S j x w I h G)
    (Haux : ∀ i : Helpers P,
      Tested Q (Fin q) Y (jetProbe k (x i.val) w (polyRow P I h G i.val)))
    (Htgt : Tested Q (Fin q) Y (jetProbe j (x P.star) w (polyRow P I h G P.star)))
    (hj : j ≤ k) :
    Accept W S Q (Fin q) Y := by
  have e (i : Helpers P) :
      Tested Q (Fin q) Y (Integral.probeMap coefficient (aux W S i)) := by
    rw [hC.auxiliary]
    exact Haux i
  have e₀ :
      Tested Q (Fin q) Y (Integral.probeMap coefficient (probe W S P.star false)) := by
    rw [hC.target]
    exact Htgt.padded hj
  exact ⟨fun i => (e i).span,e₀.span,fun i => (e i).read,e₀.read⟩

variable [DecidableEq σ] [DecidableEq P.Target]
  {v : σ → ℝ} {b : ℝ} {G' : Matrix (Decode.Row I) H K}

omit [Finite σ] in
lemma polyRow_left (hg : G' * G = 1) (i : P.I)
    (hx : Decode.Separated (x i) v b) (hv : ∀ l, v l ≤ 1)
    (hcov : Decode.Covers (I false) v (Decode.selectorCost b j))
    (hh : h false = 1) :
    StackBound.HasLeftInv (ordinary j (x i) (polyRow P I h G i)) := by
  apply change_full hg
  apply weighted_full hx hv hcov
  · simp [hh]
  · by_cases hi : i = P.star <;> simp [blockChoice,hi,pick]

theorem Coupled.test [CharZero K] {b₀ : F → H → U → K} {d : C → U → K}
    {J : C → MvPolynomial σ K}
    (hC : Coupled W S j x w I h G) (hg : G' * G = 1)
    (s : Scheme σ Y q j)
    (ht : Triple w d J)
    (hr : ∀ i, Represent w b₀ (polyRow P I h G i))
    (hw : ∀ i, Select j (x i) (fun _ => w) s.first)
    (hx : ∀ i, Decode.Separated (x i) v b) (hv : ∀ l, v l ≤ 1)
    (hcov : Decode.Covers (I false) v (Decode.selectorCost b j))
    (hh : h false = 1) (hj : j ≤ k) :
    Accept W S (supply d b₀) (Fin q) Y := by
  have full (i : P.I) := polyRow_left hg i (hx i) hv hcov hh
  exact hC.accept (fun i => tested_more s ht (hr i.val) (hw i.val) (full i.val) hj)
    (tested s ht (hr P.star) (hw P.star) (full P.star)) hj

end Consecutive.Label
