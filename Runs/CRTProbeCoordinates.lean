module

public import Runs.CRTProbeBounds

/-!
# Coordinate labels and helper heights

Both labels may use arbitrary coordinate positions. The first estimate
allows a logarithmic height tilt up to one fifth of M. At the helpers
the two disjoint blocks are subtracted with no extra norm factor.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {tag : V → MvPolynomial σ ℤ} {B : ℤ}
open Prices
variable {P : Prices T J} {A Bx : ℕ} {u v : σ}

/-- Budget of one tag whose axis orders are below A(j+1) and B(j+1). -/
theorem coordinate_tag {A B : ℕ} {u v : σ} (hw : ∀ i, 0 ≤ w i)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H))
    (k : Label.Box (A*(j+1)) (B*(j+1))) :
    ‖translate z (Label.grid (X u) (X v) k)‖ ≤
      exp (((j:ℝ)+1) * (A*w u + B*w v) * H) := by
  have hx (i : σ) : ‖translate z (X i)‖ ≤ exp (w i * H) := by
    rw [translate_X]
    refine (norm_add_le ..).trans ?_
    rw [norm_C, norm_X, Int.norm_eq_abs]
    linarith only [hz i]
  refine (grid_tag (hx u) (hx v) (mul_nonneg (hw _) hH) (mul_nonneg (hw _) hH) k).trans ?_
  rw [exp_le_exp]
  push_cast
  exact le_of_eq (by ring)

theorem tag_cost (P : Prices T J) (hJ : 8 ≤ J) (hj : 2*j ≤ J)
    (ht : 5*P.tilt ≤ P.M)
    (hc : 0 ≤ d) (hd : 2 * J * d ≤ P.g * T) :
    ((j:ℝ)+1) * d * P.wide ≤ P.tag := by
  have hJ' : 8 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hj' : 2*(j:ℝ) ≤ J := by exact_mod_cast hj
  have h1 : (j:ℝ)+1 ≤ 5/8 * J := by linarith only [hJ',hj']
  have h2 : P.wide ≤ 6/5 * P.M := by unfold wide; linarith only [ht]
  have h3 := P.main_pos
  calc
    _ ≤ 5/8 * J * d * (6/5 * P.M) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hc) h2 P.wide_nonneg (by positivity)
    _ ≤ _ := by
      unfold tag
      linarith only [mul_le_mul_of_nonneg_right hd h3.le]

def coupledGrid (I : Bool → Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℤ) (T J j : ℕ)
    (x : Λ → σ → ℤ) (u v : σ) (A B : ℕ) (a : Bool) (l : Λ)
    (k : Mon σ j × Label.Box (A*(j+1)) (B*(j+1)) ×
      Label.Box (A*(j+1)) (B*(j+1)) × Row I) : ℤ :=
  coupled I f T J j x (Label.grid (X u) (X v)) a l k.1 k.2.1 k.2.2.1 k.2.2.2

theorem Input.coordinate_saving (h : Input P I w f x B) (hw : ∀ i, 0 ≤ w i)
    (hJ : 8 ≤ J) (hj : 2*j ≤ J) (ht : 5*P.tilt ≤ P.M)
    (hc : 2 * J * (A*w u + Bx*w v) ≤ P.g * T) :
    Saving (coupledGrid I f T J j x u v A Bx) P (divisor B T J j) := by
  have hp : 0 ≤ A*w u + Bx*w v :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) (mul_nonneg (Nat.cast_nonneg _) (hw _))
  exact h.coupled_saving (by omega : j ≤ J) fun l k =>
    (coordinate_tag hw P.wide_nonneg (h.height l) k).trans
      (exp_le_exp.mpr (tag_cost P hJ hj ht hp hc))

/-- A useful coefficient for the bump in a helper bound. -/
def helperPrice (P : Prices T J) (H : ℝ) :=
  (P.g + (1+P.D) + (P.D+P.R)) * T * H

theorem helper_cost (P : Prices T J) (hH : 0 ≤ H) (a : Bool) :
    cost T J P.budget H (H + P.D*H) (P.g*T/2 * H) a ≤ helperPrice P H := by
  have htr : ((T-2*J:ℕ):ℝ) ≤ T := Nat.cast_le.mpr (Nat.sub_le ..)
  have hp := P.price_pos
  have hro := P.rows_pos
  have hw : (↑(T-2*J) : ℝ) * (H + P.D * H) ≤ T * (H + P.D * H) :=
    mul_le_mul_of_nonneg_right htr (by positivity)
  unfold cost budget helperPrice
  cases a
  · simp only [Bool.false_eq_true, ite_false]
    have h1 : P.Γ - 4*P.g ≤ 1+P.D+(P.D+P.R) := by
      linarith only [P.price_le, P.slack_pos, hp, hro]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) T)) hH]
  · simp only [ite_true]
    linarith only [hw, show 0 ≤ P.D*T*H from by positivity]

theorem helper_tags (P : Prices T J) (hH : 0 ≤ H) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H))
    (hJ : 8 ≤ J) (hj : 2*j ≤ J)
    (hc : 2 * J * (A*w u + Bx*w v) ≤ P.g * T)
    (k : Label.Box (A*(j+1)) (Bx*(j+1))) :
    ‖translate z (Label.grid (X u) (X v) k)‖ ≤ exp (P.g*T/2 * H) := by
  have hq : (j:ℝ) + 1 ≤ J := by exact_mod_cast (show j+1 ≤ J by omega)
  have hp : 0 ≤ A*w u + Bx*w v :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) (mul_nonneg (Nat.cast_nonneg _) (hw _))
  refine (coordinate_tag hw hH hz k).trans (exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_right _ hH
  linarith only [hc, mul_le_mul_of_nonneg_right hq hp]

theorem Input.helper (h : Input P I w f x B) (hw : ∀ i, 0 ≤ w i)
    (hJ : 8 ≤ J) (hj : 2*j ≤ J) (hc : 2 * J * (A*w u + Bx*w v) ≤ P.g * T)
    (hH : 0 ≤ H) (hy : ∀ l i, |(y l i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ‖f‖ ≤ exp H) (l : Λ)
    (k : Mon σ j × Label.Box (A*(j+1)) (Bx*(j+1)) ×
      Label.Box (A*(j+1)) (Bx*(j+1)) × Row I) :
    |(↑(coupledGrid I f T J j y u v A Bx false l k -
         coupledGrid I f T J j y u v A Bx true l k) : ℝ)| ≤ exp (helperPrice P H) :=
  helper_bound h.allowed hH hy (fun t => translate_bound h.degree hH (hy t) hf)
    (fun t => helper_tags P hH hw (hy t) hJ hj hc) (helper_cost P hH) l
    k.1 k.2.1 k.2.2.1 k.2.2.2

theorem Input.helper_ordinary (h : Input P I w f x B)
    (hH : 0 ≤ H) (hy : ∀ l i, |(y l i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ‖f‖ ≤ exp H) (l : Λ) (k : Mon σ j) (r : Row I) :
    |(↑(probe j I (factor f T J) (y l) false r k -
         probe j I (factor f T J) (y l) true r k) : ℝ)| ≤ exp (helperPrice P H) := by
  have hgp := P.slack_pos
  have htag : ∀ t (_ : Unit), ‖translate (y t) (1: MvPolynomial σ ℤ)‖ ≤ exp (P.g*T/2*H) := by
    intro t _
    simpa only [map_one, norm_one] using one_le_exp (show 0 ≤ P.g*T/2*H from by positivity)
  simpa only [ordinary] using
    helper_bound (tag := fun _ : Unit => 1) h.allowed hH hy
      (fun t => translate_bound h.degree hH (hy t) hf) htag (helper_cost P hH) l k () () r

end Consecutive.IntegerProbe
