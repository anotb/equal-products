module

public import Runs.RankGlobal
public import Runs.RankSubset
public import Runs.RankSelect

/-! Uniform dimensions for the one- and two-coordinate tag matrices. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Finset
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Consecutive.Label
open Fintype (card)
open Real (exp)

variable {σ K N V V' : Type} [Field K] [Fintype V] [Fintype V'] [Finite σ] [Fintype N]
variable {n J d a b : ℕ} {B Ns : ℝ}

omit [Finite σ] in
theorem TagBound.extend {w : V → MvPolynomial σ K} {x : N → σ → K}
    (hb : TagBound (tags J w x) n B Ns) (e : V' → V → K) :
    TagBound (tags J (Label.extend e w) x) n B Ns := by
  obtain ⟨hp,hw,v,hv,hc,hi⟩ := hb
  refine ⟨hp, bound_extend e hw, v,hv,hc, fun i => ?_⟩
  rw [tags_extend]
  exact (hi i).mul_right _

omit [Fintype V] [Fintype V'] in
theorem tag_grid {X Y : MvPolynomial σ K} {S : Finset σ}
    (x : N → σ → K) (hX : X.vars ⊆ S) (hY : Y.vars ⊆ S)
    (hS : S.card ≤ d) (hp : 0 < Ns)
    (h₁ : 4*(a:ℝ)*b ≤ 576*Ns)
    (h₂ : (card N:ℝ)*(J+1:ℝ)^d ≤ exp (102*(n*B)) * (576*Ns)) :
    TagBound (tags J (grid (a := a) (b := b) X Y) x) n B Ns := by
  refine ⟨hp, (grid_bound X Y).mono ?_,(J+1:ℝ)^d, by positivity,h₂,
    fun i => (local_bound J x (vars_grid hX hY) i).mono ?_⟩
  · have left : ((2*a-1:ℕ):ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast Nat.sub_le _ _
    have right : ((2*b-1:ℕ):ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast Nat.sub_le _ _
    exact (mul_le_mul left right (by positivity) (by positivity)).trans
      ((le_of_eq (by ring)).trans h₁)
  · exact pow_le_pow_right₀ (by simp) hS

/-- Target and helper counts differ by the number of retained groups.
Both scales are stated with explicit real cardinality inequalities. -/
structure Dimensions (N : Type) [Fintype N] (n J a b d : ℕ) (B Ns : ℝ) : Prop where
  pos : 0 < Ns
  total : 4*(a:ℝ)*b ≤ 576*Ns
  single : (card N:ℝ)*(J+1:ℝ)^d ≤ exp (102*(n*B)) * (576*Ns)

omit [Fintype V] [Fintype V'] in
theorem Dimensions.tags {X Y : MvPolynomial σ K} {S : Finset σ}
    (hd : Dimensions N n J a b d B Ns) (x : N → σ → K)
    (hX : X.vars ⊆ S) (hY : Y.vars ⊆ S) (hS : S.card ≤ d) :
    TagBound (Rank.tags J (grid (a := a) (b := b) X Y) x) n B Ns :=
  tag_grid x hX hY hS hd.pos hd.total hd.single

omit [Fintype V] [Fintype V'] [Finite σ] in
theorem pair_dims {k l j : ℕ} {w : ℝ} (hw : 0 < w)
    (hN : (card N:ℝ) ≤ exp (102*(n*B))*w) (hkl : (k:ℝ)*l = w)
    (hJ : J + 1 ≤ 2 * (j+1)) :
    Dimensions N n J (k*(j+1)) (l*(j+1)) 2 B (w * (j/12+1:ℕ)^2) := by
  have hj : (j:ℝ) + 1 ≤ 12 * (↑(j/12+1:ℕ) : ℝ) := by
    exact_mod_cast (show j+1 ≤ 12 * (j/12+1) by omega)
  have hJ' : (J:ℝ) + 1 ≤ 24 * (↑(j/12+1:ℕ) : ℝ) := by
    exact_mod_cast (show J+1 ≤ 24 * (j/12+1) by omega)
  constructor
  · positivity
  · rw [Nat.cast_mul, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ 4*(k*(12*(↑(j/12+1:ℕ):ℝ)))*(l*(12*(↑(j/12+1:ℕ):ℝ))) := by gcongr
      _ = _ := by rw [← hkl]; ring
  · exact (mul_le_mul hN (pow_le_pow_left₀ (by positivity) hJ' 2)
      (by positivity) (by positivity)).trans (le_of_eq (by ring))

omit [Fintype V] [Fintype V'] [Finite σ] in
theorem fixed_dims {k j : ℕ} (hk : 0 < k)
    (hN : (card N:ℝ) ≤ exp (102*(n*B))*k) (hJ : J + 1 ≤ 2 * (j+1)) :
    Dimensions N n J (k*(j+1)) 1 1 B ((k:ℝ) * (j/6+1:ℕ)) := by
  have hj : (j:ℝ) + 1 ≤ 6 * (↑(j/6+1:ℕ) : ℝ) := by
    exact_mod_cast (show j+1 ≤ 6 * (j/6+1) by omega)
  have hJ' : (J:ℝ) + 1 ≤ 12 * (↑(j/6+1:ℕ) : ℝ) := by
    exact_mod_cast (show J+1 ≤ 12 * (j/6+1) by omega)
  have hc : (0:ℝ) ≤ (k:ℝ) * (↑(j/6+1:ℕ) : ℝ) := by positivity
  constructor
  · positivity
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith only [hc, mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg k)]
  · rw [pow_one]
    refine (mul_le_mul hN hJ' (by positivity) (by positivity)).trans ?_
    linarith only [mul_nonneg (Real.exp_pos (102*(n*B))).le hc]

end Consecutive.Rank
