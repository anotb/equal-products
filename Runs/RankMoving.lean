module

public import Runs.RankFibreForms
public import Runs.CRTMatching

/-! The ordinary integer grid and the arithmetic readout. Evaluation
vectors are reduced functorially at every prime. Only target orders
larger than j are padded with zeroes. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open Consecutive.Decode Consecutive.Label
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Witt
open MvPolynomial NumberField Filter
open Real (exp)

variable {P : ProbeParameters} {σ K V : Type} [Field K] [Fintype σ]
  {j J a b d T : ℕ} {Ns : ℝ}

theorem IntegralDims.small [Fintype P.Target] [Fintype V]
    {M : Tags P (Mon σ J) V (𝓞 K)} (D : IntegralDims P σ M a b d Ns)
    {A : Finset (Helpers P)} (hA : (A.card : ℝ) ≤ exp (101*P.X)) :
    SmallTags M Ns A :=
  Eventually.of_forall fun _ _ φ => ⟨D.target φ,D.helpers φ A hA⟩

namespace Moving

def columns (K : Type) [Field K] (j J : ℕ) (x : P.I × P.Target → σ → ℤ)
    (w : V → MvPolynomial σ ℤ) : Tags P (Mon σ J) V (𝓞 K) :=
  allTags P j J (fun v => MvPolynomial.map (Int.castRingHom _) (w v))
    (fun i t => Int.castRingHom _ ∘ x (i,t))

def ordinary (K : Type) [Field K] (J T : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (f : MvPolynomial σ ℤ) (x : P.I × P.Target → σ → ℤ) :
    Rows P (Row I) (Mon σ J) (𝓞 K) :=
  fun i t => (Decode.probe J I (IntegerProbe.factor f T J) (x i) t).map (Int.castRingHom _)

variable {x : P.I × P.Target → σ → ℤ} {w : V → MvPolynomial σ ℤ}
    {f : MvPolynomial σ ℤ} {I : Bool → Finset (σ →₀ ℕ)}

omit [Fintype σ] in
theorem columns_eq (K : Type) [Field K] (j J : ℕ) (x : P.I × P.Target → σ → ℤ)
    (w : V → MvPolynomial σ ℤ) (i : P.I) (t : P.Target) :
    columns K j J x w i t =
    (allTags P j J w (fun i t => x (i,t)) i t).map (Int.castRingHom _) := by
  rw [columns,allTags,allTags]
  split
  · exact (congrFun ((map_keep (Int.castRingHom (𝓞 K))
      (fun o : Mon σ J => o.val.degree ≤ j) (tags J w (fun k => x (i,k)))).trans
      (congrArg (keepOrders (fun o : Mon σ J => o.val.degree ≤ j))
        (map_tags (Int.castRingHom (𝓞 K)) w (fun k => x (i,k)) J))) t).symm
  · exact (congrFun (map_tags (Int.castRingHom (𝓞 K)) w (fun k => x (i,k)) J) t).symm

theorem coupled_monomials (I : Bool → Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℤ)
    (T J : ℕ) (x : P.Target → σ → ℤ) (w : V → MvPolynomial σ ℤ) (a : Bool) :
    couple (tags J w x) (fun l => Decode.probe J I (IntegerProbe.factor f T J) (x l) a) =
      IntegerProbe.coupled I f T J J x w a := by
  rw [IntegerProbe.coupled, ← couple_tags]
  congr 1
  funext l
  ext r m
  simp only [Decode.probe,Matrix.of_apply,IntegerProbe.row]
  split <;> simp

theorem on_grid (K : Type) [Field K] (j J T : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (x : P.I × P.Target → σ → ℤ) (w : V → MvPolynomial σ ℤ)
    (f : MvPolynomial σ ℤ) :
    IntegerProbe.OnGrid j (columns K j J x w) (ordinary K J T I f x) f T x w := by
  intro i a l o v v' r
  have he : Readout.probe (columns K j J x w) (ordinary K J T I f x) i a l o v v' r =
      (couple (allTags P j J w (fun i t => x (i,t)) i)
        (fun t => Decode.probe J I (IntegerProbe.factor f T J) (x (i,t)) a) l o v v' r :
        ℤ) := by
    simp [Readout.probe,columns_eq,ordinary,couple,Int.cast_sum]
  rw [he,allTags]
  by_cases h : i = P.star
  · rw [ite_eq_left h,keep_couple,coupled_monomials (P := P)]
    by_cases ho : o.val.degree ≤ j
    · simp [h,ho,not_lt.mpr ho]
    · simp [h,ho,lt_of_not_ge ho]
  · simp [h,coupled_monomials (P := P)]

end Moving
end Consecutive.Rank
