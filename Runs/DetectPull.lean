module

public import Runs.DetectProject

/-!
# Integer-coordinate substitution on Witt polynomials

An integer polynomial coding pulls back the identity and contact
conditions. It commutes with projection to the p^m powers of the base
slots. Weighted degree and energy can be estimated before substitution.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ τ : Type*} {s p m : ℕ}

def liftPoly (K : Type*) [CommRing K] (q : MvPolynomial σ ℤ) : MvPolynomial σ K :=
  MvPolynomial.map (Int.castRingHom K) q

def digits {n : ℕ} (θ : σ) (y : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ i, X (y i) * X θ ^ i.val

variable {K : Type*} [Field K]

def pull (p : ℕ) [Fact p.Prime] (Q : τ → MvPolynomial σ ℤ) :
    WP τ s K →ₐ[K] WP σ s K :=
  waeval (fun j => expandW (liftPoly (W p s K) (Q j)))

def readAt [Fact p.Prime] (Q : τ → MvPolynomial σ ℤ) (z : σ → W p s K)
    (j : τ) : W p s K := eval z (liftPoly (W p s K) (Q j))

variable [Fact p.Prime] {Q : τ → MvPolynomial σ ℤ}

theorem pull_degree {f : WP τ s K} {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}
    (hf : Deg (scaledWt p v) d f) (hQ : ∀ i, Deg w (v i) (Q i)) :
    Deg (scaledWt p w) d (pull p Q f) :=
  hf.waeval_scaled fun i => ((hQ i).map (Int.castRingHom (W p s K))).expandW_scaled

theorem pull_energy [CharP K p] {f : WP τ s K} {e : ℝ} (Q : τ → MvPolynomial σ ℤ)
    (hf : Deg (energy p) e f) : Deg (energy p) e (pull p Q f) :=
  hf.waeval_energy fun _ => WEnergy.expandW _

theorem pull_eval (Q : τ → MvPolynomial σ ℤ) (z : σ → W p s K) (f : WP τ s K) :
    waeval z (pull p Q f) = waeval (readAt Q z) f := by
  rw [pull, algHom_waeval]
  exact waeval_congr (fun _ => map_waeval_expandW_self ..) f

theorem pull_jet {z : σ → W p s K} {ρ : ℝ} {f g : WP τ s K}
    (h : Jet (readAt Q z) ρ f g) : Jet z ρ (pull p Q f) (pull p Q g) :=
  Jet.expandW (F := fun i => liftPoly (W p s K) (Q i)) h

variable [CharP K p]

@[simp] theorem project_lift (q : MvPolynomial σ ℤ) :
    (W.base (expandW (liftPoly (W p (m+1) K) q))) ^ (p^m) =
      project p m (liftPoly K q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [liftPoly, map_C, Int.coe_castRingHom, map_intCast]
    have hp := map_intCast (iterateFrobenius (WP σ (m+1) K) p m) a
    rw [iterateFrobenius_def] at hp
    simpa using hp
  | add q r hq hr =>
    simp only [liftPoly, map_add, add_pow_char_pow] at *
    rw [hq, hr]
  | mul_X q i hq =>
    simp only [liftPoly, map_mul, map_X, expandW_X, base_wx, mul_pow, project_X] at *
    rw [hq]

/-- First substitute the integer polynomials and then take projected
bases, or first project and then substitute on Witt vectors. -/
theorem pull_project (Q : τ → MvPolynomial σ ℤ) (f : MvPolynomial τ K) :
    pull p Q (project p m f) = project p m (aeval (fun i => liftPoly K (Q i)) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pull, algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, map_mul, aeval_X, project_X, map_pow]
    unfold pull
    rw [waeval_X, ← W.base_apply, project_lift]

/-- A raw coordinate in the projected and ordinary descriptions. -/
theorem pull_base (Q : τ → MvPolynomial σ ℤ) (i : τ) :
    pull p Q (X (i, (0 : Fin (m+1))) ^ (p^m) : WP τ (m+1) K) =
      project p m (liftPoly K (Q i)) := by
  rw [← project_X, pull_project, aeval_X]

theorem pull_base_power (Q : τ → MvPolynomial σ ℤ) (i : τ) (b : ℕ) :
    pull p Q (X (i, (0 : Fin (m+1))) ^ (b*p^m) : WP τ (m+1) K) =
      project p m (liftPoly K (Q i) ^ b) := by
  rw [mul_comm b, pow_mul, map_pow, pull_base, map_pow]

end Consecutive.Detect
