module

public import Runs.DetectOutput
public import Runs.ProjBinom
public import Runs.WittEvaluate

/-!
# Pulling the fixed detector through an integer code

The first coordinate and the unit are raw. The second coordinate,
the common divisor and the two quotients can be encoded by integer
polynomials. Congruences below refer to all normalized centers.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Elim Five Six
open scoped Polynomial

variable {σ K : Type} [Field K] {p s m k l z b C₀ W₀ D e n : ℕ}

def xy (Q : Six → MvPolynomial σ ℤ) (i : Bool) := Q (five (coord i))

def xySub (Q : Six → MvPolynomial σ ℤ) :
    MvPolynomial Bool K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => liftPoly K (xy Q i)

def unitPower (K : Type) [Field K] (Q : Six → MvPolynomial σ ℤ) (j : ℕ) :=
  liftPoly K (Q unit) ^ j

def divPower (K : Type) [Field K] (Q : Six → MvPolynomial σ ℤ) (b : ℕ) :=
  liftPoly K (Q (five common)) ^ b

def leadingTerm (Q : Six → MvPolynomial σ ℤ) (t : K[X]) (z : ℕ) :=
  xySub Q (atX t * X true ^ z)

def fixedFactor (K : Type) [Field K] (Q : Six → MvPolynomial σ ℤ) (B n z b : ℕ) :=
  divPower K Q b * leadingTerm Q (scaledT K B n) z

theorem lift_deg {w : σ → ℝ} {d : ℝ} {P : MvPolynomial σ ℤ} (h : Deg w d P) :
    Deg w d (liftPoly K P) := h.map _

theorem xySub_deg {Q : Six → MvPolynomial σ ℤ} {v : Six → ℝ} {w : σ → ℝ}
    {P : MvPolynomial Bool K} {d : ℝ}
    (hQ : ∀ i, Deg w (v i) (Q i)) (h : Deg (fun i => v (five (coord i))) d P) :
    Deg w d (xySub Q P) := h.aeval fun i => lift_deg (hQ (five (coord i)))

theorem leading_degree {Q : Six → MvPolynomial σ ℤ} {v : Six → ℝ} {w : σ → ℝ}
    {t : K[X]} (z : ℕ) (hQ : ∀ i, Deg w (v i) (Q i)) (hv : ∀ i, 0 ≤ v i)
    (ht : t.natDegree ≤ n) :
    Deg w (n * v (five (coord false)) + z * v (five (coord true))) (leadingTerm Q t z) := by
  have ⟨hx,hy⟩ := atXY_degrees (d:=z) ht
  exact xySub_deg hQ (deg_of_sides hx hy (fun _ => hv _))

variable [Fact p.Prime]

theorem pull_six (Q : Six → MvPolynomial σ ℤ) (f : WP Bool s K) :
    pull p Q (onSix p f) = pull p (xy Q) f := by
  rw [onSix,algHom_waeval]
  exact waeval_congr (fun _ => map_waeval_wx ..) _

theorem pull_six_eval (Q : Six → MvPolynomial σ ℤ) (T : σ → W p s K) (f : WP Bool s K) :
    waeval T (pull p (xy Q) f) = waeval (readAt Q T) (onSix p f) := by
  rw [← pull_six, pull_eval]

variable [CharP K p]

theorem pull_two_bases (Q : Six → MvPolynomial σ ℤ) (P : MvPolynomial Bool K) :
    pull p (xy Q) (toBases p m P) = project p m (xySub Q P) := pull_project ..

theorem pull_six_bases (Q : Six → MvPolynomial σ ℤ) (P : MvPolynomial Bool K) :
    pull p Q (onSix p (toBases p m P)) = project p m (xySub Q P) := by
  rw [pull_six, pull_two_bases]

theorem fixed_contact {κ : Bool → W p (m+1) K} {g : WP Bool (m+1) K}
    {L : WP Six (m+1) K} {lx ly : ℝ}
    (h : SixContact b W₀ lx ly (inner k) (positive l) κ g L)
    {Q : Six → MvPolynomial σ ℤ} {T : σ → W p (m+1) K}
    (hT : Normalized (inner k) (positive l) κ (readAt Q T)) :
    Jet T ((p:ℝ)^m/2)
      (project p m (unitPower K Q (denExp m W₀)) * pull p (xy Q) g)
      (project p m (divPower K Q b) * pull p Q L) := by
  have hj := pull_jet (Q := Q) (z := T) (h.jet _ hT)
  rw [map_mul, map_mul, pull_base_power, pull_base_power] at hj
  rw [← pull_six]
  exact hj

/-- Nonvanishing after an arbitrary coding of the original targets. -/
theorem fixed_nonvanishing {Q : Six → MvPolynomial σ ℤ} {T : σ → W p (m+1) K}
    {x y B b₀ : ℕ} {u : ℤ}
    (hT : readAt Q T = target p m K x y k l b₀ B u)
    (hu : u ≤ k) (hx : 3*k+1 ≤ x) (hy : 0 < y) (hB : 0 < B) (hn : 0 < n)
    (hp : x+k+n < p) (hpy : y < p) (hpB : B < p) (j b z : ℕ) :
    eval (point T) (unitPower K Q j) ≠ 0 ∧
      eval (point T) (fixedFactor K Q B n z b) ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := target_nonvanishing (K:=K) hu hx hy hB hn hp hpy hpB l m b₀ z j b
  rw [← hT, ← pull_eval, pull_base_power] at h₁
  rw [← hT, ← pull_eval, map_mul (pull p Q), pull_base_power, pull_six_bases,
    ← map_mul (project p m), project_eval] at h₂
  rw [project_eval] at h₁
  exact ⟨h₁,h₂⟩

/-- Weighted bound on the pulled-back contact multipliers. -/
theorem contact_bounds {κ : Bool → W p (m+1) K} {g : WP Bool (m+1) K}
    {L : WP Six (m+1) K} {lx ly : ℝ}
    (h : SixContact b W₀ lx ly (inner k) (positive l) κ g L)
    {Q : Six → MvPolynomial σ ℤ} {v : Six → ℝ} {w : σ → ℝ}
    (hQ : ∀ i, Deg w (v i) (Q i)) (hv : ∀ i, 0 ≤ v i) :
    WPBound p w
      ((lx * v (five (coord false)) + ly * v (five (coord true)) +
        W₀ * (v (five common) + v (five (aux false)) + v (five (aux true))) +
        denExp m W₀ * v unit) * (p:ℝ)^m)
      (W₀ * (p:ℝ)^m) (pull p Q L) :=
  ⟨pull_degree (h.deg v hv) hQ, pull_energy Q h.en⟩

theorem input_bounds {g : WP Bool (m+1) K} {dx dy e : ℝ}
    (h : TwoBounds p dx dy e g) {Q : Six → MvPolynomial σ ℤ}
    {v : Six → ℝ} {w : σ → ℝ} (hQ : ∀ i, Deg w (v i) (Q i)) (hv : ∀ i, 0 ≤ v i) :
    WPBound p w ((dx * v (five (coord false)) + dy * v (five (coord true))) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (pull p (xy Q) g) :=
  ⟨pull_two h (hv _) (hv _) (hQ _) (hQ _), pull_energy (xy Q) h.en⟩

end Consecutive.Detect
