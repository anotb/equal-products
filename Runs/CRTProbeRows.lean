module

public import Runs.CRTProbeNorm
public import Runs.LabelExpansion

/-!
# Height and divisibility of coupled Taylor probes

The coefficient is extracted from the full product of both tags with
the probe row. The ordinary probe is recovered by choosing both tags
to be the constant one.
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

/-- The original two row blocks before coupling. -/
def factor (f : MvPolynomial σ ℤ) (T J : ℕ) (a : Bool) : MvPolynomial σ ℤ :=
  if a then f ^ (T-2*J) else 1

def row (I : Bool → Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℤ)
    (T J : ℕ) (a : Bool) (r : Row I) : MvPolynomial σ ℤ :=
  if r.1 = a then factor f T J a * monomial r.2.val 1 else 0

def coupled (I : Bool → Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℤ) (T J j : ℕ)
    (x : Λ → σ → ℤ) (tag : V → MvPolynomial σ ℤ) (a : Bool) :
    Label.Probe Λ (Mon σ j) V (Row I) ℤ :=
  Label.jetProbe j x tag (fun _ => row I f T J a)

theorem ordinary (l : Λ) (a : Bool) (r : Row I) (m : Mon σ j) :
    coupled I f T J j x (fun _ : Unit => 1) a l m () () r =
      probe j I (factor f T J) (x l) a r m := by
  simp only [coupled, Label.jetProbe, one_mul, row, probe, Matrix.of_apply]
  split <;> simp

theorem coupled_dvd (hB : ∀ l, B ∣ eval (x l) f)
    (T J : ℕ) (tag : V → MvPolynomial σ ℤ) (l : Λ)
    (m : Mon σ j) (v v' : V) (r : Row I) :
    B ^ (T - (2*J+j)) ∣ coupled I f T J j x tag true l m v v' r := by
  simp only [coupled, Label.jetProbe, row, factor, ite_true]
  split
  · rw [mul_left_comm]
    exact multiplier_dvd (hB l) _ _ _ _
  · simp

theorem coupled_congr {N : ℕ} (hx : ∀ l i, x l i ≡ y l i [ZMOD N])
    (f : MvPolynomial σ ℤ) (T J : ℕ) (tag : V → MvPolynomial σ ℤ)
    (a : Bool) (l : Λ) (m : Mon σ j) (v v' : V) (r : Row I) :
    coupled I f T J j x tag a l m v v' r ≡
    coupled I f T J j y tag a l m v v' r [ZMOD N] :=
  translate_coeff_congr (hx l) _ _

theorem difference_congr {N : ℕ} (hx : ∀ l i, x l i ≡ y l i [ZMOD N])
    (f : MvPolynomial σ ℤ) (T J : ℕ) (tag : V → MvPolynomial σ ℤ)
    (l : Λ) (m : Mon σ j) (v v' : V) (r : Row I) :
    coupled I f T J j x tag false l m v v' r -
      coupled I f T J j x tag true l m v v' r ≡
    coupled I f T J j y tag false l m v v' r -
      coupled I f T J j y tag true l m v v' r [ZMOD N] :=
  (coupled_congr hx f T J tag false l m v v' r).sub
    (coupled_congr hx f T J tag true l m v v' r)

theorem ordinary_congr {N : ℕ} (hz : ∀ i, z i ≡ z' i [ZMOD N])
    (f : MvPolynomial σ ℤ) (T J : ℕ) (a : Bool) (m : Mon σ j) (r : Row I) :
    probe j I (factor f T J) z a r m ≡
      probe j I (factor f T J) z' a r m [ZMOD N] := by
  simp only [probe, Matrix.of_apply]
  split
  · exact translate_coeff_congr hz _ _
  · rfl

/-- Uniform bound for either integer row, before attaching evaluation tags. -/
theorem row_norm {budget : Bool → ℝ} (hI : ∀ a, ∀ t ∈ I a, weight w t ≤ budget a)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ‖translate z f‖ ≤ exp d) (T J : ℕ) (a : Bool) (r : Row I) :
    ‖translate z (row I f T J a r)‖ ≤
      exp ((if a then ((T-2*J:ℕ):ℝ) * d else 0) + budget a * H) := by
  rcases r with ⟨b,r⟩
  dsimp only [row]
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl]
    refine translate_multiply ?_ (translate_monomial_bound (hI a r.val r.property) hH hz)
    cases a
    · simp [factor]
    · exact translate_power hf _
  · rw [ite_eq_right h, map_zero, norm_zero]
    exact (exp_pos _).le

def cost (T J : ℕ) (budget : Bool → ℝ) (H d e : ℝ) (a : Bool) :=
  e + e + ((if a then ((T-2*J:ℕ):ℝ) * d else 0) + budget a * H)

/-- Height after multiplying by both evaluation tags, with arbitrary
tag polynomials and weighted support sets. -/
theorem coupled_bound {budget : Bool → ℝ}
    (hI : ∀ a, ∀ t ∈ I a, weight w t ≤ budget a)
    (hH : 0 ≤ H) (hx : ∀ l i, |(x l i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ∀ l, ‖translate (x l) f‖ ≤ exp d)
    (htag : ∀ l v, ‖translate (x l) (tag v)‖ ≤ exp e)
    (T J : ℕ) (a : Bool) (l : Λ) (m : Mon σ j) (v v' : V) (r : Row I) :
    |(↑(coupled I f T J j x tag a l m v v' r) : ℝ)| ≤ exp (cost T J budget H d e a) :=
  translate_coeff_bound (translate_multiply (translate_multiply (htag l v) (htag l v'))
    (row_norm hI hH (hx l) (hf l) T J a r)) _

theorem rowset_budget [Finite σ] (hw : ∀ i, 0 < w i) (budget : Bool → ℝ) :
    ∀ a, ∀ t ∈ rowset hw (budget a), weight w t ≤ budget a :=
  fun _ _ ht => (mem_rowset hw).mp ht

theorem grid_tag {X Y : MvPolynomial σ ℤ} (hX : ‖translate z X‖ ≤ exp d)
    (hY : ‖translate z Y‖ ≤ exp e) (hd : 0 ≤ d) (he : 0 ≤ e)
    {a b : ℕ} (v : Label.Box a b) :
    ‖translate z (Label.grid X Y v)‖ ≤ exp (a*d + b*e) := by
  refine (translate_multiply (translate_power hX v.1.val) (translate_power hY v.2.val)).trans ?_
  exact exp_le_exp.mpr (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v.1.isLt.le) hd)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v.2.isLt.le) he))

end Consecutive.IntegerProbe
