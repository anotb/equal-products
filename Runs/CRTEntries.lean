module

public import Runs.CRTMatching
public import Runs.CRTProbeParameters

/-!
# The pretransport price conditions for the moving pair

Rows, tags and ordinary powers use the same index sets as the decoder.
The arithmetic is verified on the entire joint Taylor coefficient.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {P : ProbeParameters} {K : Type} [Field K] {T J j : ℕ}
variable {σ V H O : Type}
variable {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ}
variable [Fintype σ]
variable {x : P.I × P.Target → σ → ℤ}
variable {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {tag : V → MvPolynomial σ ℤ}
variable {G : Readout.Tags P (Mon σ J) V (𝓞 K)}
variable {S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K)}
variable {D : Prices T J} {B : ℤ} {w : σ → ℝ}

theorem abs_cast (v : InfinitePlace K) (c : ℤ) :
    v (((c : 𝓞 K) : K)) = |(c:ℝ)| := by
  change v (Readout.coefficient (c:𝓞 K)) = _
  rw [map_intCast, v.map_intCast, Int.norm_eq_abs]

theorem OnGrid.entries (hg : OnGrid j G S f T x tag)
    (hH : D.H = P.H) (hζ : P.σ.zeta ≤ D.ζ) (hT : 0 ≤ P.H)
    (hj : j ≤ J)
    (hi : Input D I w f (fun l => x (P.star,l)) B)
    (ht : ∀ l v, ‖translate (x (P.star,l)) (tag v)‖ ≤ exp D.tag)
    (hh : ∀ i : Readout.Helpers P, ∀ l o u v r,
      |(↑(coupled I f T J J (fun l => x (i.val,l)) tag false l o u v r -
        coupled I f T J J (fun l => x (i.val,l)) tag true l o u v r) : ℝ)| ≤
        exp (exp (-140 * P.X) * Readout.weight P T)) :
    Readout.Entries T G S D.first (Prices.divisor B T J j) := by
  have hs := hi.coupled_saving hj ht
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v l o u u' r
    rw [hg.target,abs_cast,pad]
    split
    · exact hs.arch l (⟨o.val, by assumption⟩, u, u', r)
    · simp [(exp_pos _).le]
  · intro l o u u' r
    rw [hg.target,pad]
    split
    · exact map_dvd (Int.castRingHom (𝓞 K)) (hs.finite l (⟨o.val, by assumption⟩, u, u', r))
    · simp
  · intro v l o u u' r
    simp only [Readout.delta, Pi.sub_apply, hg.target, ← Int.cast_sub, abs_cast, pad]
    split
    · rename_i ho
      refine (helper_bound hi.allowed D.wide_nonneg hi.height hi.norm ht D.upper l
        (⟨o.val,ho⟩ : Mon σ j) u u' r).trans ?_
      rw [exp_le_exp, hH, Readout.weight]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hT]
    · simp [(exp_pos _).le]
  · intro i v l o u u' r
    simp only [Readout.delta, Pi.sub_apply, hg.helper i, ← Int.cast_sub, abs_cast]
    exact hh i l o u u' r
  · rw [Readout.weight, ← hH, ← mul_assoc]
    exact D.first_upper
  · refine le_trans ?_ hs.gain
    rw [Readout.weight, hH]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right hζ (mul_nonneg (Nat.cast_nonneg _) hT)) _

variable {A Bx : ℕ} {u v : σ}

/-- A direct grid criterion. The only remaining helper scalar cost
is the effective logarithmic height in the weighted box. -/
theorem OnGrid.grid_entries
    {G : Readout.Tags P (Mon σ J) (Label.Box (A*(j+1)) (Bx*(j+1))) (𝓞 K)}
    (hg : OnGrid j G S f T x (Label.grid (X u) (X v)))
    (hH : D.H = P.H) (hζ : P.σ.zeta ≤ D.ζ) (hT : 0 ≤ P.H)
    (hJ : 8 ≤ J) (hj : 2*j ≤ J) (hw : ∀ i, 0 ≤ w i)
    (hi : Input D I w f (fun l => x (P.star,l)) B)
    (ht : 5 * D.tilt ≤ D.M)
    (hc : 2 * J * (A*w u + Bx*w v) ≤ D.g * T)
    {E' : ℝ} (hE : 0 ≤ E')
    (hy : ∀ i : Readout.Helpers P, ∀ l k, |(x (i.val,l) k : ℝ)| + 1 ≤ exp (w k * E'))
    (hf : ‖f‖ ≤ exp E')
    (he : helperPrice D E' ≤ exp (-140 * P.X) * Readout.weight P T) :
    Readout.Entries T G S D.first (Prices.divisor B T J j) := by
  have hp : 0 ≤ A*w u + Bx*w v :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) (mul_nonneg (Nat.cast_nonneg _) (hw _))
  refine hg.entries hH hζ hT (by omega) hi (fun l a =>
    (coordinate_tag hw D.wide_nonneg (hi.height l) a).trans
      (exp_le_exp.mpr (tag_cost D hJ hj ht hp hc))) ?_
  intro i l o a b r
  exact (helper_bound hi.allowed hE (hy i) (fun t => translate_bound hi.degree hE (hy i t) hf)
    (fun t => helper_tags D hE hw (hy i t) hJ hj hc) (helper_cost D hE) l o a b r).trans
      (exp_le_exp.mpr he)

end Consecutive.IntegerProbe
