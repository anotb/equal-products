module

public import Runs.RankFibreLift
public import Runs.RankMoving

/-! Paired integral matrices at every target and every helper label.
The raw probe is obtained without an extra denominator scale. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank.FibrePair

open Consecutive.Label Consecutive.Fibre Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {P : ProbeParameters} {σ K : Type} [Field K] {q : σ} {B N T L J j : ℕ}
  {x : P.I × P.Target → σ → 𝓞 K} {M : MvPolynomial σ K}
  {I : Bool → Finset (σ →₀ ℕ)}

def coords (x : P.I × P.Target → σ → 𝓞 K) (i : P.I) (t : P.Target) :=
  coefficient ∘ x (i,t)

def columns (q : σ) (B T j J L : ℕ) (x : P.I × P.Target → σ → 𝓞 K) :=
  allTags P j J (vec K q B T L) (coords x)

def scale (K : Type) [Field K] (N J : ℕ) (p : Mon σ J × Mon σ J) :=
  weight K N J p.2

structure Model (q : σ) (B N T j J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (x : P.I × P.Target → σ → 𝓞 K) where
  W : Tags P (Mon σ J) (Fin L) (𝓞 K)
  S : Rows P (Decode.Row I) (Mon σ J) (𝓞 K)
  tags_eq : tagsMap W coefficient =
    fun i t => rowScale (scale K N J) (columns q B T j J L x i t)
  rows_eq : ∀ i a, rowsMap S coefficient i a = rows q B N T J I M (coefficient ∘ x i) a

variable [CharZero K]

def build (q : σ) (B N T j J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (x : P.I × P.Target → σ → 𝓞 K)
    (hx : ∀ i, JetLabel coefficient q B N (coefficient ∘ x i))
    (hM : ∀ i, translate (coefficient ∘ x i) M ∈ integralJets σ coefficient N.lcmUpto)
    (hT : 0 < T) (hL : L ≤ N*T) (hi : ∀ t, ∀ i ∈ I t, i q < N*T) :
    Model q B N T j J L I M x := by
  classical
  have htag (i : P.I) (t : P.Target) (p : Mon σ J × Mon σ J) (v : Fin L × Fin L) :
      ∃ a : 𝓞 K, coefficient a = rowScale (scale K N J) (columns q B T j J L x i t) p v := by
    have hh := integral_piece (z := coords x i) t (hx (i,t)) hT hL p v
    unfold columns allTags
    by_cases h : i = P.star
    · rw [ite_eq_left h,rowScale,Matrix.of_apply,keepOrders,Matrix.of_apply]
      split
      · exact hh
      · exact ⟨0,by simp⟩
    · rw [ite_eq_right h]
      exact hh
  choose w hw using htag
  have hr (i : P.I × P.Target) (a : Bool) (r : Decode.Row I) (o : Mon σ J) :=
    integral_row (hx i) hT hi (hM i) a r o
  choose y hy using hr
  refine ⟨fun i t => Matrix.of (w i t),fun i a => Matrix.of (y i a),?_,?_⟩
  · funext i t
    ext p v
    exact hw i t p v
  · intro i a
    ext r o
    exact hy i a r o

def build_fixed (q : σ) (B N T j J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    {n : ℕ} (b m : ℕ) (D Y : MvPolynomial σ ℤ) (x : P.I × P.Target → σ → 𝓞 K)
    (hx : ∀ i, JetLabel coefficient q B N (coefficient ∘ x i))
    (hn : n ≤ N)
    (hT : 0 < T) (hL : L ≤ N*T) (hi : ∀ t, ∀ i ∈ I t, i q < N*T) :
    Model q B N T j J L I (multiplier K q B n b m D Y) x :=
  build q B N T j J L I _ x hx (fun i => (hx i).multiplier_mem hn b m D Y)
    hT hL hi

namespace Model

variable (A : Model q B N T j J L I M x) [Fintype P.Target] [Fintype σ]

def dims [Nonempty P.Target] (hB : 0 < B)
    (hT : 0 < T) (hL : L ≤ N*T) (hl : L = Fintype.card P.Target * (j+1))
    (hj : J+1 ≤ 2*(j+1)) :
    IntegralDims P σ A.W L 1 1 ((Fintype.card P.Target:ℝ)*(j/6+1:ℕ)) := by
  refine ⟨columns q B T j J L x, scale K N J, ?_, A.tags_eq⟩
  refine ⟨j,coords x,vec K q B T L,vecFamily K q (by exact_mod_cast hB.ne')
    (by exact_mod_cast Nat.factorial_ne_zero N) hT hL,?_,rfl⟩
  rw [hl]
  exact Uniform.fixed hj

end Model
end Consecutive.Rank.FibrePair
