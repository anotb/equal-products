module

public import Runs.CRTCleared

/-!
# Common-divisor contact on a grid of integer shifts

This is part (i) of the grid lemma. It takes the local simultaneous
Witt-vector contacts and proves the global jet identity and all the
announced multiplier bounds.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open Five
variable {p m b C : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {I J : Finset ℤ} {dx dy : ℝ}

omit [Fact p.Prime] in
theorem degree_bound (hI : I.Nonempty) (hJ : J.Nonempty) (v : Five → ℝ) (hv : ∀ i, 0 ≤ v i) :
    exponent p m b C * v (coord false) + exponent p m b C * v (coord true) +
      (dx*(p:ℝ)^m * v (coord false) + dy*(p:ℝ)^m * v (coord true) +
        3 * ((cut (m+1) b C * p^m : ℕ) : ℝ) * price (two I J) (m+1) v) ≤
    ((dx + bound m b C * I.card) * v (coord false) +
      (dy + bound m b C * J.card) * v (coord true) +
        bound m b C * (v common + v (aux false) + v (aux true))) * (p:ℝ)^m := by
  let T := sides (two I J) v
  let P := (p:ℝ)^m
  let q := (cut (m+1) b C : ℝ)
  let s := ((m+1:ℕ):ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hP : 0 ≤ P := pow_nonneg (Nat.cast_nonneg _) _
  have hT : 0 ≤ T := sides_nn (two I J) hv
  have hr := rest_nn hv
  have h : v (coord false) + v (coord true) ≤ T :=
    add_le_add (le_mul_of_one_le_left (hv _) (Nat.one_le_cast.mpr (card_pos.mpr hI)))
      (le_mul_of_one_le_left (hv _) (Nat.one_le_cast.mpr (card_pos.mpr hJ)))
  have hdiff : 0 ≤ s*q*P*(T - (v (coord false) + v (coord true))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hR : 0 ≤ (C + (4*s+3)*q) * P * rest v := by positivity
  have hS : 0 ≤ C * P * T := by positivity
  simp only [bound, exponent, price, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  unfold T at hS hdiff
  simp only [sides, two, rest, Bool.false_eq_true, ite_false, ite_true] at hR hS hdiff ⊢
  unfold P q s at hR hdiff
  unfold P at hS
  push_cast at hR hdiff ⊢
  linarith only [hdiff,hR,hS]

omit [Fact p.Prime] in
theorem energy_bound :
    C * (p:ℝ)^m + 2 * ((m+1:ℕ):ℝ) * ((cut (m+1) b C * p^m : ℕ) : ℝ) ≤
      bound m b C * (p:ℝ)^m := by
  simp only [bound, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow]
  rw [add_mul, ← mul_assoc]
  gcongr
  linarith only [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) 1]

omit [Fact p.Prime] in
theorem exponent_positive (hp : 0 < p) : 0 < exponent p m b C := by
  unfold exponent cut
  positivity

/-- Local contact at each pair of negative shifts gives a single
multiplier at all simultaneous centers. The proof does not remove
centers where a depleted product vanishes. -/
theorem contact [CharP K p] (hI : I.Nonempty) (hJ : J.Nonempty)
    (hu : Set.InjOn (Int.cast : ℤ → K) ↑I) (hv : Set.InjOn (Int.cast : ℤ → K) ↑J)
    {f : WP Bool (m+1) K} (hx : 0 ≤ dx) (hy : 0 ≤ dy)
    (hf : Bounds p (dx * (p:ℝ)^m) (dy * (p:ℝ)^m) (C * (p:ℝ)^m) f)
    (hl : ∀ i ∈ I, ∀ j ∈ J, Local p b (point p (m+1) K i j) f)
    {a : Bool × Fin (m+1) →₀ ℕ} (ha : weight (wt p) a ≤ 4 * (m+1:ℕ) * (p:ℝ)^m) :
    ∃ L, Contact (p := p) b (bound m b C) dx dy I J f a L := by
  have hc : ∀ i ∈ I, ∀ j ∈ J, ∃ L, Cleared (p := p) b C dx dy I J i j f a L :=
    fun i hi j hj => clear_pair hi hj hx hy hf (hl i hi j hj) ha
  choose! L hL using hc
  have hpos : 0 < exponent p m b C := exponent_positive (Fact.out : p.Prime).pos
  let A := partition hI hu hpos
  let B := partition hJ hv hpos
  let M := combine A B (X (coord false, 0)) (X (coord true, 0)) L
  refine ⟨M, ?_, ?_, ?_⟩
  · intro v h
    exact (combine_scaled A B (L := L) (h (coord false)) (h (coord true))
      (fun i hi j hj => (hL i hi j hj).deg v h)).mono (degree_bound hI hJ v h)
  · exact (combine_energy A B (L := L) (x := coord false) (y := coord true)
      (fun i hi j hj => (hL i hi j hj).en)).mono energy_bound
  · intro z hz hz'
    exact assemble A B (L := L) (fun i hi j hj => (hL i hi j hj).jet z hz hz')

end Consecutive.WittGrid.CRT
