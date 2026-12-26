module

public import Runs.CRTComplements
public import Runs.DecodePair
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Projective substitution on Witt jets

A unit scale need not have a global inverse in the coordinate ring.
In the quotient by the jet ideal it has an inverse given by a finite
geometric sum. This gives an ordinary Witt-polynomial substitution
near each center, including all the helper centers.

The ideal test follows the method of OpenAI's
`OAI.NumberTheory.Vojta.Geometry.Jacobian.WittRetraction`.
Here it is used over an arbitrary coefficient field.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Decode
open Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {z : σ → W p s K} {μ : W p s K} {d radius : ℝ}

/-- Homogeneous coordinates for one simulation label. -/
def lift (μ : W p s K) (z : σ → W p s K) : Option σ → W p s K
  | none => μ
  | some i => μ * z i

namespace Projective

private def tail (w : σ → W p s K) (r : ℝ) : Ideal (WP σ s K) where
  carrier := {f | Jet w r f 0}
  zero_mem' := Jet.refl _
  add_mem' {f g} hf hg := by
    change Jet _ _ _ _
    simpa only [add_zero] using Jet.add hf hg
  smul_mem' a _ hf := by
    change Jet _ _ _ _
    simpa only [smul_eq_mul, mul_zero] using Jet.mul_left hf a

variable [CharP K p]

omit [NeZero s] in
theorem jet_test {f g : WP σ s K}
    (h : ∀ (A : Type) [CommRing A] [CharP A p] [Algebra K A] (x : σ → W p s A),
      (∀ f' g' : WP σ s K, Jet z radius f' g' → waeval x f' = waeval x g') →
      waeval x f = waeval x g) : Jet z radius f g := by
  let A := (WP σ s K) ⧸ tail z radius
  let q : WP σ s K →ₐ[K] A := Ideal.Quotient.mkₐ K _
  have hq {f' g'} : q f' = q g' ↔ Jet z radius f' g' :=
    Ideal.Quotient.eq.trans Jet.sub_zero_iff
  apply hq.mp
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim ..
  have := CharP.of_ringHom_of_ne_zero (algebraMap K A) p (Fact.out : p.Prime).ne_zero
  rw [algHom_eq_waeval p q, algHom_eq_waeval p q g]
  exact h A _ fun a b hab => by
    rw [← algHom_eq_waeval, ← algHom_eq_waeval]
    exact hq.mpr hab

/-- Geometric correction starting from an inverse of the value at the center. -/
def inverseAt (ν : W p s K) (n : ℕ) : MvPolynomial (Option σ) (W p s K) :=
  C ν * ∑ j ∈ Finset.range (n*s), (1 - X none * C ν) ^ j

omit [NeZero s] [CharP K p] in
theorem inverseAt_mul (ν : W p s K) (n : ℕ) :
    X none * (inverseAt (σ := σ) ν n) = 1 - (1 - X none * C ν)^(n*s) := by
  rw [inverseAt, ← mul_assoc]
  have h := mul_neg_geom_sum (1 - (X none : MvPolynomial (Option σ) (W p s K)) * C ν) (n*s)
  rw [sub_sub_cancel] at h
  exact h

omit [CharP K p] in
theorem inverseAt_center {ν : W p s K} (hν : μ * ν = 1) (z : σ → W p s K)
    {n : ℕ} (hn : 0 < n) :
    μ * eval (lift μ z) (inverseAt ν n) = 1 := by
  have hh := congrArg (eval (lift μ z)) (inverseAt_mul ν n)
  simpa [lift, hν, zero_pow (Nat.mul_pos hn (NeZero.pos s)).ne'] using hh

omit [CharP K p] in
/-- On the jet quotient, a scalar that vanishes at the center is
nilpotent. After the additional power s this holds in Witt vectors. -/
theorem inverseAt_test {ν : W p s K} (hν : μ * ν = 1) {n : ℕ} (hn : radius < n)
    {A : Type} [CommRing A] [CharP A p] [Algebra K A] {x : Option σ → W p s A}
    (h : ∀ f g : WP (Option σ) s K, Jet (lift μ z) radius f g → waeval x f = waeval x g) :
    x none * W.map (waeval x) (expandW (inverseAt ν n)) = 1 := by
  let F : MvPolynomial (Option σ) (W p s K) := 1 - X none * C ν
  have hF : waeval (lift μ z) (W.base (expandW F)) = 0 := by
    rw [← W.base_map, map_waeval_expandW_self]
    simp [F, lift, hν]
  have hN : W.base ((W.map (waeval x) (expandW F)) ^ n) = 0 := by
    rw [map_pow, W.base_map, ← map_pow]
    exact (h _ _ (jet_pow_zero hF hn)).trans (map_zero _)
  have h0 := W.pow_s_eq_zero hN
  rw [← pow_mul] at h0
  have hh := congrArg (W.map (waeval x) ∘ expandW) (inverseAt_mul (σ := σ) ν n)
  simp only [Function.comp_apply, map_mul, expandW_X, map_waeval_wx] at hh
  rw [hh]
  change W.map (waeval x) (expandW (1 - F ^ (n*s))) = 1
  rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow, h0, sub_zero]

/-- This tuple is local in the center. The final decoder will be global. -/
def quotientAt (ν : W p s K) (n : ℕ) (i : σ) : MvPolynomial (Option σ) (W p s K) :=
  inverseAt ν n * X (some i)

omit [CharP K p] in
theorem jet_quotientAt {ν : W p s K} (hν : μ * ν = 1) {n : ℕ} (hn : 0 < n)
    {f g : WP σ s K} (h : Jet z radius f g) :
    Jet (lift μ z) radius
      (waeval (fun i => expandW (quotientAt ν n i)) f)
      (waeval (fun i => expandW (quotientAt ν n i)) g) := by
  refine Jet.expandW (F := quotientAt ν n) ?_
  have he : (fun i => eval (lift μ z) (quotientAt ν n i)) = z := by
    funext i
    rw [quotientAt, map_mul, eval_X, lift, mul_left_comm, ← mul_assoc,
      inverseAt_center hν z hn, one_mul]
  rw [he]
  exact h

end Projective
end Consecutive.Decode
