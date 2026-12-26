module

public import Runs.CRTProbeSaving

/-!
# Joint arithmetic output of the integer probes

The same divisor and the same archimedean comparison apply to all
targets, rows, columns, and evaluation tags at once.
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
variable {P : Prices T J}

structure Saving {Λ Ω : Type} (S : Bool → Λ → Ω → ℤ) (P : Prices T J)
    (g : ℤ) : Prop where
  positive : 0 < g
  gain : P.first + P.ζ * (T * P.H) ≤ log |(g:ℝ)|
  arch : ∀ l k, |(S false l k : ℝ)| ≤ exp P.first
  finite : ∀ l k, g ∣ S true l k
  upper : ∀ a l k, |(S a l k : ℝ)| ≤ exp (3 * T * P.H)

/-- The monomials have coefficient one. The factor f is charged M for
its coefficient norm. -/
structure Input (P : Prices T J) (I : Bool → Finset (σ →₀ ℕ)) (w : σ → ℝ)
    (f : MvPolynomial σ ℤ) (x : Λ → σ → ℤ) (B : ℤ) : Prop where
  allowed : ∀ a, ∀ t ∈ I a, weight w t ≤ P.budget a
  height : ∀ l i, |(x l i : ℝ)| + 1 ≤ exp (w i*P.wide)
  degree : Deg w P.D f
  coeff : ‖f‖ ≤ exp P.M
  positive : 0 < B
  div : ∀ l, B ∣ eval (x l) f
  mass : (P.Γ - P.g)*P.M ≤ log |(B:ℝ)|

theorem Input.norm (h : Input P I w f x B) (l : Λ) :
    ‖translate (x l) f‖ ≤ exp P.multiplier := by
  unfold Prices.multiplier
  rw [add_comm]
  exact translate_bound h.degree P.wide_nonneg (h.height l) h.coeff

theorem Input.coupled_saving (h : Input P I w f x B)
    (hj : j ≤ J) (htags : ∀ l v, ‖translate (x l) (tag v)‖ ≤ exp P.tag) :
    Saving (Ω := Mon σ j × V × V × Row I)
      (fun a l k => coupled I f T J j x tag a l k.1 k.2.1 k.2.2.1 k.2.2.2)
      P (divisor B T J j) := by
  have hb := coupled_bound (j := j) h.allowed P.wide_nonneg h.height h.norm htags T J
  refine ⟨divisor_positive h.positive _ _ _, P.gain hj h.mass,
    fun l k => (hb false l _ _ _ _).trans (exp_le_exp.mpr P.first_cost),
    fun l k => coupled_dvd h.div _ _ _ l _ _ _ _,
    fun a l k => (hb a l _ _ _ _).trans (exp_le_exp.mpr (P.upper a))⟩

theorem Input.ordinary_saving (h : Input P I w f x B) (hj : j ≤ J) :
    Saving (Ω := Row I × Mon σ j)
      (fun a l k => probe j I (factor f T J) (x l) a k.1 k.2)
      P (divisor B T J j) := by
  have hs := h.coupled_saving (tag := fun _ : Unit => 1) hj
    (fun _ _ => by simpa using one_le_exp P.tag_nonneg)
  refine ⟨hs.positive, hs.gain, ?_, ?_, ?_⟩
  · intro l k; simpa only [ordinary] using hs.arch l (k.2, (), (), k.1)
  · intro l k; simpa only [ordinary] using hs.finite l (k.2, (), (), k.1)
  · intro a l k; simpa only [ordinary] using hs.upper a l (k.2, (), (), k.1)

theorem Input.grid_saving (h : Input P I w f x B)
    {X Y : MvPolynomial σ ℤ} {a b : ℕ} (hj : j ≤ J)
    (hX : ∀ l, ‖translate (x l) X‖ ≤ exp d)
    (hY : ∀ l, ‖translate (x l) Y‖ ≤ exp e)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hsize : a*d + b*e ≤ P.tag) :
    Saving (Ω := Mon σ j × Label.Box a b × Label.Box a b × Row I)
      (fun q l k => coupled I f T J j x (Label.grid X Y) q l k.1 k.2.1 k.2.2.1 k.2.2.2)
      P (divisor B T J j) :=
  h.coupled_saving hj fun l v =>
    (grid_tag (hX l) (hY l) hd he v).trans (exp_le_exp.mpr hsize)

/-- The two row blocks are disjoint, so subtraction at a helper
does not even cost a factor two. -/
theorem helper_bound {budget : Bool → ℝ}
    (hI : ∀ a, ∀ t ∈ I a, weight w t ≤ budget a)
    (hH : 0 ≤ H) (hx : ∀ l i, |(x l i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ∀ l, ‖translate (x l) f‖ ≤ exp d)
    (htag : ∀ l v, ‖translate (x l) (tag v)‖ ≤ exp e)
    {R : ℝ} (hb : ∀ a, cost T J budget H d e a ≤ R)
    (l : Λ) (m : Mon σ j) (v v' : V) (r : Row I) :
    |(↑(coupled I f T J j x tag false l m v v' r -
         coupled I f T J j x tag true l m v v' r) : ℝ)| ≤ exp R := by
  have hw (a : Bool) :
      |(↑(coupled I f T J j x tag a l m v v' r) : ℝ)| ≤ exp R :=
    (coupled_bound hI hH hx hf htag T J a l m v v' r).trans
      (exp_le_exp.mpr (hb a))
  cases hr : r.1
  · have ht : coupled I f T J j x tag true l m v v' r = 0 := by
      simp [coupled, Label.jetProbe, row, hr]
    rw [ht, sub_zero]
    exact hw false
  · have ht : coupled I f T J j x tag false l m v v' r = 0 := by
      simp [coupled, Label.jetProbe, row, hr]
    rw [ht, zero_sub, Int.cast_neg, abs_neg]
    exact hw true

end Consecutive.IntegerProbe
