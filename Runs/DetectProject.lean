module

public import Runs.DetectAssembly
public import OAI.NumberTheory.ABC.Witt.Expand
public import OAI.NumberTheory.ABC.Witt.JetInverse

/-!
# The projected bases are constant on short jets

The entire division table can be imposed on the underlying scalar
points. The formal equality on the Witt jets follows from this file.
No bound on the degree of the quotient or remainder is needed for the
congruence.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ τ K : Type*} [Field K] {p m : ℕ}

def project (p m : ℕ) : MvPolynomial σ K →ₐ[K] WP σ (m+1) K :=
  aeval fun i => X (i, (0 : Fin (m+1))) ^ (p^m)

def point (z : σ → W p (m+1) K) (i : σ) : K := (z i).slot 0 ^ (p^m)

@[simp] theorem project_X (p m : ℕ) (i : σ) :
    project (K := K) p m (X i) = X (i, (0 : Fin (m+1))) ^ (p^m) :=
  aeval_X _ _

@[simp] theorem project_C (p m : ℕ) (a : K) :
    project (σ := σ) p m (C a) = C a := by simp [project, algebraMap_eq]

theorem project_degree {w : σ → ℝ} {c : ℝ} {f : MvPolynomial σ K}
    (hf : Deg w c f) : WPBound p w (c*(p:ℝ)^m) 0 (project p m f) := by
  constructor
  · rw [mul_comm]
    refine (hf.scaled (pow_nonneg (Nat.cast_nonneg p) m)).aeval ?_
    intro i
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.cast_pow]
    exact (Deg.X (w := scaledWt p w) (by simp [scaledWt, wt])).pow _
  · have hz : Deg 0 0 f := fun a _ => (weight_zero a).le
    refine hz.aeval ?_
    intro i
    simpa [energy] using (Deg.X (w := energy p) (i := (i,(0 : Fin (m+1))))
      (R := K) le_rfl).pow (p^m)

@[simp] theorem project_eval (z : σ → W p (m+1) K) (f : MvPolynomial σ K) :
    waeval z (project p m f) = eval (point z) f := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, map_mul, hf, project_X, map_pow, waeval_X, map_mul, eval_X]; rfl

variable [Fact p.Prime] [CharP K p]

theorem jet_project (z : σ → W p (m+1) K) {ρ : ℝ} (hρ : ρ < (p:ℝ)^m)
    (f : MvPolynomial σ K) : Jet z ρ (project p m f) (C (eval (point z) f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add]; exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul]
    apply hf.mul
    have hh : waeval z (X (i, (0 : Fin (m+1))) - C ((z i).slot 0) : WP σ (m+1) K) = 0 := by
      simp
    have h := jet_pow_zero hh (n:=p^m) (d:=ρ) (by simpa using hρ)
    rw [sub_pow_char_pow, Jet.sub_zero_iff] at h
    rw [project_X, eval_X, point, map_pow]
    exact h

theorem jet_project_eq (z : σ → W p (m+1) K) {ρ : ℝ} (hρ : ρ < (p:ℝ)^m)
    {f g : MvPolynomial σ K} (h : eval (point z) f = eval (point z) g) :
    Jet z ρ (project p m f) (project p m g) := by
  have hf := jet_project z hρ f
  rw [h] at hf
  exact hf.trans (jet_project z hρ g).symm

theorem jet_table (z : σ → W p (m+1) K) {ρ : ℝ} (hρ : ρ < (p:ℝ)^m)
    {d U r t q : MvPolynomial σ K}
    (h : eval (point z) d * eval (point z) U =
      eval (point z) r + eval (point z) t * eval (point z) q) :
    Jet z ρ (project p m d * project p m U)
      (project p m r + project p m t * project p m q) := by
  rw [← map_mul, ← map_mul, ← map_add]
  exact jet_project_eq z hρ (by simpa using h)

end Consecutive.Detect
