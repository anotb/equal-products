module

public import Runs.ProjDegree
public import Runs.HighLabelsCenters
public import Runs.HighLabelsPoints
public import Runs.DecodeFromPair

/-!
# The simultaneous decoder for the complete label family

The ordinary probes have integer entries before choosing p. The same
decoder reads all target rows and annihilates all helper differences.
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final
open Consecutive.Decode Consecutive.IntegerProbe
open OAI.NumberTheory.Transcendence.PolyAction

variable {Λ K : Type} [Field K] {p m b T j : ℕ} [Fact p.Prime] [CharP K p]
  {A k l N C₀ W₀ B B' L J e k₀ : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G : ℝ}

omit [Fact p.Prime] [CharP K p] in
theorem probe_map {σ : Type} (I : Bool → Finset (σ →₀ ℕ))
    (q : MvPolynomial σ ℤ) (z : σ → ℤ) (a : Bool) :
    (probe j I (factor q T j) z a).map (Int.castRingHom K) =
      probe j I (Decode.multiplier (liftPoly K q) T j) (fun i => (z i : K)) a := by
  let φ := Int.castRingHom K
  have he : φ ∘ z = (fun i => (z i : K)) := rfl
  have hf : MvPolynomial.map φ (factor q T j a) = Decode.multiplier (liftPoly K q) T j a := by
    cases a <;> simp [factor, Decode.multiplier, liftPoly, φ]
  ext t d
  simp only [Matrix.map_apply, probe, Matrix.of_apply]
  split
  · rw [← coeff_map_apply, map_translate, map_mul, MvPolynomial.map_monomial, map_one]
    change coeff _ (translate (φ ∘ z) (MvPolynomial.map φ _ * _)) = _
    rw [he, hf]
  · exact map_zero _

theorem center_witt {ι : Type} {len : Entry ι → ℕ} (z : Col len → ℤ) :
    center (witt p m K z) = fun i => (z i : K) := by
  funext i
  exact congrFun (base_witt (m:=m) (p:=p) (K:=K) z) i

theorem probe_witt (I : Bool → Finset (Col len →₀ ℕ))
    (q : MvPolynomial (Col len) ℤ) (z : Col len → ℤ) (a : Bool) :
    (probe j I (factor q T j) z a).map (Int.castRingHom K) =
      probe j I (Decode.multiplier (liftPoly K q) T j) (center (witt p m K z)) a := by
  rw [center_witt, probe_map]

variable [Fintype Λ] [DecidableEq Λ] {S : Set (Col len → ℤ)} {x : Λ → Col len → ℤ}

theorem Admissible.q_degree (ha :
    Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v) :
    Deg (weights len c ω) (movingCap A e C₀ W₀ δ U G R)
      (liftPoly K (mZero len b (movingLeading e k l N))) :=
  (ha.degree.mono (ha.gamma_le_cap C₀)).map _

variable {ρ b₀ : ℝ}

def Γ (Δ : ℝ) (e k l N : ℕ) (c : Bool → ℝ) :=
  Δ + movingLeadingCost e k l N (c false) (c true)

theorem Supply.decoder [Fintype K] [PerfectRing K p] {ι : Type}
    (sp : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (z : ι → Col len → ℤ) (target : Λ → ι) (hz : ∀ i, z i ∈ S)
    (hc : IntegerCenters k l b B B' e N len S (z ∘ target))
    (hk : 20*k < p) (hl : 20*l < p) (he : e < p)
    (hchar : charThreshold e k l ≤ p) (hcard : Fintype.card Λ < Fintype.card K)
    (hp : ∀ a, (eval (z (target a)) (mZero len b (movingLeading e k l N))).natAbs < p)
    (hw : ∀ i, 0 < weights len c ω i) (hw' : ∀ i, weights len c ω i ≤ 1)
    (pl : Plan (Γ Δ e k l N c) g (movingCap A e C₀ W₀ δ U G R) b₀ ρ)
    (hT : 1 ≤ ρ*T) (hsize : Fintype.card (Col len) ≤ T) (hj : j = ⌊ρ*T⌋₊)
    (hsep : Separated (fun a => center (witt p m K (z (target a)))) (weights len c ω) b₀) :
    let H := movingCap A e C₀ W₀ δ U G R
    let I := sets hw (Γ Δ e k l N c) g H T
    let q := mZero len b (movingLeading e k l N)
    SimCert (fun i => witt p m K (z i))
      (fun i a => (probe j I (factor q T j) (z i) a).map (Int.castRingHom K))
      false target ((H+3)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  obtain ⟨_,_,_,F,G',hfg⟩ := sp.realize ha hc hk hl he hchar hcard hp
  let H := movingCap A e C₀ W₀ δ U G R
  let I := sets hw (Γ Δ e k l N c) g H T
  let q := mZero len b (movingLeading e k l N)
  let y := fun i => witt p m K (z i)
  have h' := from_pair (z:=y) (target:=target) pl hw hw' hT hsize hj
    (ha.q_degree (K:=K) (C₀:=C₀))
    (fun i => Set.mem_image_of_mem (witt p m K) (hz i)) hfg hsep
  have heq : (fun i a => (probe j I (factor q T j) (z i) a).map (Int.castRingHom K)) =
      (fun i => probe j I (Decode.multiplier (liftPoly K q) T j) (center (y i))) :=
    funext fun i => funext fun a => probe_witt _ _ _ _
  dsimp only
  rw [heq]
  exact h'

end Consecutive.HighLabels
