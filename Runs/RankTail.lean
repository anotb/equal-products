module

public import Runs.RankStack

/-!
# Tagging the high-discrepancy expansion

At each selected channel, split the discrepancy into common and
individual parts. Only the subsets of the selected channels are used.
Thus the pattern count before the tail cutoff is exactly 3^n.
This adapts OpenAI's `ABC.Cost.TailStackRank` (Apache 2.0).
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (exp)

variable {I X Y F R Z : Type} [Field F] {n : ℕ}

theorem sum_patterns (n : ℕ) :
    (∑ J : Finset (Fin n), (2 : ℝ) ^ J.card) = 3 ^ n := by
  have h := prod_one_add (f := fun _ : Fin n => (2 : ℝ)) univ
  simpa [show (1 : ℝ) + 2 = 3 by norm_num] using h.symm

theorem expand {J : Finset (Fin n)} (P Q : Fin n → Matrix Y X F)
    (h : ∀ j ∉ J, P j = 0) :
    piKronecker (P + Q) = ∑ K ∈ J.powerset, piKronecker (K.piecewise P Q) := by
  classical
  refine (piKroneckerMulti.map_add_univ P Q).trans ?_
  symm
  refine sum_subset (subset_univ _) ?_
  intro K _ hk
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (mt mem_powerset.mpr hk)
  exact piKronecker_eq_zero _ (i := j) (by simp [hj,h j hj'])

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype R] [Fintype Z]
variable {W : I → Matrix R Z F} {r d e u v β lam κ B : ℝ}
variable {J K : Finset (Fin n)}

theorem pattern_bound {A : I → Fin n → Matrix Y X F}
    (hd : d ≤ 0) (he : e ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcost : card I * exp (r * e) * v ≤ exp (r * d) * u)
    (hcount : 2*r ≤ J.card) (hK : K ⊆ J)
    (h : ∀ j ∈ J \ K, LowRank (exp d * card X) (vcat fun i => A i j))
    (g : ∀ i, ∀ j ∈ K, LowRank (exp e * card X) (A i j))
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (exp (r*d) * (card X : ℝ)^n * u)
      (tagged W fun i => piKronecker (A i)) := by
  have hdis : Disjoint (J \ K) K := sdiff_disjoint
  apply (rank_pattern hdis h g hw hw').mono
  by_cases hsize : r ≤ K.card
  · have hl : exp ((J \ K).card*d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd)
    have ht : exp (K.card * e) ≤ exp (r*e) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hsize he)
    calc
      _ ≤ 1 * (card X : ℝ)^n * (card I * exp (r * e) * v) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity))
          ((min_le_right ..).trans (by gcongr)) (le_min hu (by positivity)) (by positivity)
      _ ≤ 1 * (card X : ℝ)^n * (exp (r*d)*u) := by gcongr
      _ = _ := by ring
  · have hc : ((J \ K).card : ℝ) + K.card = J.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hK
    have sm : exp ((J \ K).card*d) ≤ exp (r*d) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hd)
    exact mul_le_mul (mul_le_mul_of_nonneg_right sm (by positivity))
      (min_le_left ..) (le_min hu (by positivity)) (by positivity)

theorem rank_outer {Δ : I → Fin n → Matrix Y X F} (Q : I → Fin n → Matrix Y X F)
    (hs : HasSplit lam κ B Δ)
    (hd : -lam * B ≤ 0) (he : -κ * B ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcost : card I * exp (r * (-κ * B)) * v ≤ exp (r * (-lam * B)) * u)
    (hcount : 2*r ≤ J.card)
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (2^J.card * (exp (r*(-lam * B)) * (card X : ℝ)^n * u))
      (tagged W fun i => piKronecker (J.piecewise (Δ i) (Q i))) := by
  choose E E' hΔ hE hE' using hs
  let C i := J.piecewise (fun j => E j i) (Q i)
  let T i := J.piecewise (fun j => E' j i) (0 : Fin n → Matrix Y X F)
  have eqn (i : I) : piKronecker (J.piecewise (Δ i) (Q i)) =
      ∑ K ∈ J.powerset, piKronecker (K.piecewise (T i) (C i)) := by
    have : J.piecewise (Δ i) (Q i) = T i + C i := by
      funext j
      by_cases hj : j ∈ J <;> simp [hj, C, T, hΔ, add_comm]
    rw [this]
    exact expand _ _ (fun j hj => by simp [T,hj])
  rw [funext eqn, tagged_sum]
  set c := exp (r*(-lam * B)) * (card X : ℝ)^n * u
  suffices h : ∀ K ∈ J.powerset, LowRank c
      (tagged W fun i => piKronecker (K.piecewise (T i) (C i))) by
    simpa only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow,
      Nat.cast_ofNat] using LowRank.finset_sum (r := fun _ => c) h
  intro K hK
  refine pattern_bound hd he hu hv hcost hcount (mem_powerset.mp hK) ?_ ?_ hw hw'
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    simpa [hj,hj',C] using hE j
  · intro i j hj
    simpa [hj,mem_powerset.mp hK hj,T] using hE' j i

/-- Rank of the high-discrepancy tail coupled to a varying family of tags. -/
theorem rank_tail (P Q : I → Fin n → Matrix Y X F)
    (hs : HasSplit lam κ B (fun i j => P i j - Q i j))
    (hd : -lam * B ≤ 0) (he : -κ * B ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcost : card I * exp (r * (-κ * B)) * v ≤ exp (r * (-lam * B)) * u)
    (hr : 2*r ≤ β*n)
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (3^n * (exp (r*(-lam * B)) * (card X : ℝ)^n * u))
      (tagged W fun i => tail β (P i) (Q i)) := by
  unfold tail
  rw [tagged_sum]
  let c := exp (r*(-lam * B)) * (card X : ℝ)^n * u
  refine (LowRank.finset_sum (r := fun J => 2^J.card * c) (fun J hj =>
    rank_outer Q hs hd he hu hv hcost (hr.trans (mem_filter.mp hj).2.le) hw hw')).mono ?_
  rw [← Finset.sum_mul, ← sum_patterns]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
    (by unfold c; positivity)

end Consecutive.Rank
