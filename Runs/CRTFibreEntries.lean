module

public import Runs.CRTFibreMatch
public import Runs.FibreSaving

/-!
# Arithmetic readout for binomial probes

The two rows have disjoint support, so taking their difference
does not enlarge the archimedean bound. The target uses the common
integer representative before passage to the number field.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
namespace Binomial
variable {σ K R : Type} [Field K] [CommRing R]
variable {T J j b B n m N L d ℓ : ℕ} {q : σ} {I : Bool → Finset (σ →₀ ℕ)}
variable {D Y : MvPolynomial σ ℤ}
variable [Fintype σ] {P : ProbeParameters}
variable {x : P.I × P.Target → σ → 𝓞 K}
variable {G : Readout.Tags P (Mon σ J) (Fin L) (𝓞 K)}
variable {S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K)}
variable {z : P.Target → σ → ℤ} {A : Bool → P.Target → Fibre.ProbeIndex I j L → ℤ}
variable {Q : Prices T J} {g : ℤ}

theorem OnFibre.other_zero (hg : OnFibre j G S q B N T n b m D Y x)
    (i : P.I) (a : Bool) (l : P.Target) (o : Mon σ J) (u v : Fin L)
    (r : Row I) (h : r.1 ≠ a) :
    Readout.coefficient (Readout.probe G S i a l o u v r) = 0 := by
  change (Readout.probe G S i a l o u v r : K) = 0
  rw [hg]
  simp [entry, Fibre.coupledProbe, h]

theorem OnFibre.delta_bound (hg : OnFibre j G S q B N T n b m D Y x)
    (i : P.I) (w : InfinitePlace K) (l : P.Target)
    (o : Mon σ J) (u v : Fin L) (r : Row I) {R : ℝ}
    (h : ∀ a, w ((Readout.probe G S i a l o u v r : 𝓞 K) : K) ≤ R) :
    w ((Readout.delta G S i l o u v r : 𝓞 K) : K) ≤ R := by
  change w (Readout.coefficient (Readout.delta G S i l o u v r)) ≤ R
  simp only [Readout.delta, Pi.sub_apply, map_sub]
  cases hr : r.1
  · rw [hg.other_zero i true l o u v r (by simp [hr]),sub_zero]
    exact h false
  · rw [hg.other_zero i false l o u v r (by simp [hr]),zero_sub]
    have he : w (-1:K) = 1 := by simpa using w.map_intCast (-1)
    rw [neg_eq_neg_one_mul,map_mul,he,one_mul]
    exact h true

theorem OnFibre.target_integer (hg : OnFibre j G S q B N T n b m D Y x)
    (hz : ∀ l k, x (P.star,l) k = (z l k : 𝓞 K))
    (hc : ∀ a l k, (A a l k : K) = Fibre.targetArray K q B N T J j L n b m D Y I z a l k)
    (l : P.Target) (a : Bool) (o : Mon σ J) (u v : Fin L) (r : Row I) :
    Readout.probe G S P.star a l o u v r =
      if h : o.val.degree ≤ j then (A a l (⟨o.val,h⟩,u,v,r) : 𝓞 K) else 0 := by
  apply Subtype.ext
  change Readout.coefficient _ = Readout.coefficient _
  rw [hg.target]
  by_cases h : o.val.degree ≤ j
  · rw [ite_eq_right (not_lt.mpr h), dite_eq_left h, map_intCast, hc]
    have he : Readout.coefficient ∘ x (P.star,l) = fun i => (z l i : K) := by
      funext i
      rw [Function.comp_apply, hz, map_intCast]
    rw [he]
    rfl
  · rw [ite_eq_left (lt_of_not_ge h), dite_eq_right h, map_zero]

theorem OnFibre.entries (hg : OnFibre j G S q B N T n b m D Y x)
    (hH : Q.H = P.H) (hζ : P.σ.zeta ≤ Q.ζ) (hT : 0 ≤ P.H)
    (hz : ∀ l k, x (P.star,l) k = (z l k : 𝓞 K))
    (hs : Saving A Q g)
    (hc : ∀ a l k, (A a l k : K) = Fibre.targetArray K q B N T J j L n b m D Y I z a l k)
    (hh : ∀ i : Readout.Helpers P, ∀ (w : InfinitePlace K) l o (u v : Fin L) (r : Row I) a,
      w (entry K q B N T J n b m D Y (Readout.coefficient ∘ x (i.val,l)) a u v r o)
        ≤ exp (exp (-140 * P.X) * Readout.weight P T)) :
    Readout.Entries T G S Q.first g := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro w l o u v r
    rw [hg.target_integer hz hc]
    split
    · rw [abs_cast]
      exact hs.arch l _
    · simp [(exp_pos _).le]
  · intro l o u v r
    rw [hg.target_integer hz hc]
    split
    · exact map_dvd (Int.castRingHom (𝓞 K)) (hs.finite l _)
    · simp
  · intro w l o u v r
    apply hg.delta_bound
    intro a
    rw [hg.target_integer hz hc]
    split
    · rw [abs_cast]
      refine (hs.upper a l _).trans (exp_le_exp.mpr ?_)
      rw [Readout.weight,hH]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hT]
    · simp [(exp_pos _).le]
  · intro i w l o u v r
    apply hg.delta_bound
    intro a
    change w (Readout.coefficient _) ≤ _
    rw [hg.helper i]
    exact hh i w l o u v r a
  · rw [Readout.weight, ← hH, ← mul_assoc]
    exact Q.first_upper
  · refine le_trans ?_ hs.gain
    rw [Readout.weight, hH]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right hζ (mul_nonneg (Nat.cast_nonneg _) hT)) _

end Binomial

end Consecutive.IntegerProbe
