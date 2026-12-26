module

public import Runs.LabelBasis
public import Runs.DecodeSelector
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas

/-! Cardinal Hermite polynomials on an arbitrary finite set over a field.
All derivatives here are ordinary Taylor coefficients. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)


variable {K σ V N U : Type} [Field K] {k j : ℕ}

open Polynomial in
theorem hermite {d : Finset K} {a : K} (ha : a ∈ d) (k i : ℕ) :
    ∃ f : K[X], f.natDegree < d.card * (k+1) ∧
      ∀ b ∈ d, (X-C b)^(k+1) ∣ f - (if a = b then (X-C b)^i else 0) := by
  let g := fun b : K => (X-C b)^(k+1)
  let P := ∏ b ∈ d.erase a, g b
  let Q := ∏ b ∈ d, g b
  have hcop : IsCoprime P (g a) := by
    apply IsCoprime.prod_left
    intro b hb
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1).isUnit).pow
  obtain ⟨r,s,h⟩ := hcop
  let F := (X-C a)^i * (r*P)
  have hmon (b : K) : (g b).Monic := (monic_X_sub_C b).pow _
  have hm : Q.Monic := monic_prod_of_monic _ _ fun b _ => hmon b
  have hdeg : Q.natDegree = d.card * (k+1) := by
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun b _ => hmon b)]
    simp [g,natDegree_pow]
  have hne : Q ≠ 1 := by
    intro hx
    have hd := Finset.card_pos.mpr (show d.Nonempty from ⟨a,ha⟩)
    have hpos : 0 < d.card * (k+1) := by positivity
    rw [← hdeg,hx,natDegree_one] at hpos
    omega
  refine ⟨F %ₘ Q, (natDegree_modByMonic_lt F hm hne).trans_eq hdeg, ?_⟩
  intro b hb
  have hg : g b ∣ Q := Finset.dvd_prod_of_mem g hb
  have hrest := hg.trans (dvd_modByMonic_sub F Q)
  have h₀ : g b ∣ F - (if a = b then (X-C b)^i else 0) := by
    by_cases he : a = b
    · subst b
      rw [ite_eq_left rfl]
      refine ⟨-(X-C a)^i*s, ?_⟩
      unfold F
      rw [show r*P = 1-s*g a by rw [eq_sub_iff_add_eq,h]]
      ring
    · rw [ite_eq_right he,sub_zero]
      exact (Finset.dvd_prod_of_mem g (Finset.mem_erase.mpr ⟨Ne.symm he,hb⟩)).trans
        ((dvd_mul_left P r).trans (dvd_mul_left (r*P) _))
  simpa only [sub_add_sub_cancel] using dvd_add hrest h₀

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

def subAxis (Z : MvPolynomial σ K) := Polynomial.eval₂RingHom (C (σ := σ) (R := K)) Z

lemma subAxis_X (Z : MvPolynomial σ K) : subAxis Z Polynomial.X = Z :=
  Polynomial.eval₂_X ..

lemma subAxis_C (Z : MvPolynomial σ K) (b : K) :
    subAxis Z (Polynomial.C b) = C b := Polynomial.eval₂_C ..

lemma subAxis_lin (Z : MvPolynomial σ K) {f : Polynomial K} (hf : f.natDegree < j) :
    subAxis Z f = lin (fun i : Fin j => f.coeff i.val) (fun i => Z ^ i.val) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
  rw [map_sum]
  unfold lin
  simp only [map_mul, map_pow, subAxis_C, subAxis_X]
  rw [← Fin.sum_univ_eq_sum_range]

lemma agree_axis {f g : Polynomial K} (x : σ → K) (Z : MvPolynomial σ K)
    (hd : (Polynomial.X-Polynomial.C (eval x Z))^(k+1) ∣ f-g) :
    Agree k (translate x (subAxis Z f)) (translate x (subAxis Z g)) := by
  intro o
  obtain ⟨H,hH⟩ := hd
  rw [← sub_eq_zero, ← coeff_sub_apply, ← map_sub, ← map_sub, hH,
    map_mul,map_pow,map_sub,subAxis_X,subAxis_C,map_mul,map_pow,map_sub,translate_C]
  exact Decode.coeff_pow_vanish (by simp [constantCoeff_translate]) _ o

theorem axis_select (Z : MvPolynomial σ K) {d : Finset K} {a : K} (ha : a ∈ d)
    (k i : ℕ) (hj : d.card * (k+1) ≤ j) :
    ∃ c : Fin j → K, ∀ x : σ → K, eval x Z ∈ d →
      Agree k (translate x (lin c (fun u => Z ^ u.val)))
        (if a = eval x Z then (translate x Z - C (eval x Z)) ^ i else 0) := by
  obtain ⟨f,hf,hfd⟩ := hermite ha k i
  refine ⟨fun u => f.coeff u.val, fun x hx => ?_⟩
  rw [← subAxis_lin _ (hf.trans_le hj)]
  have ht := agree_axis x Z (hfd _ hx)
  by_cases he : a = eval x Z <;> simpa [he, subAxis_X,subAxis_C] using ht

end Consecutive.Label
