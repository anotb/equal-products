module

public import Runs.CRTMultiorder
public import Runs.PriceHeight

/-!
# Local column matches for readout

We first transfer a congruence of the integer coupled probes into
a local bound before transport. All Taylor shifts act at the same
site. The transport can then be inserted by the integral column lemma.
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

section IntegralMap
variable [NumberField K] [Fintype O]
variable {G : Readout.Tags P O V (𝓞 K)} {S : Readout.Rows P H O (𝓞 K)}

theorem abv_dvd (w : FinPlace K) {ℓ b : ℕ} {x : 𝓞 K} (h : (ℓ : 𝓞 K)^b ∣ x) :
    w.abv (x : K) ≤ w.abv ((ℓ:K)^b) := by
  obtain ⟨a, rfl⟩ := h
  change w.abv (Readout.coefficient ((ℓ:𝓞 K)^b * a)) ≤ _
  rw [map_mul, map_pow, map_natCast, map_mul]
  exact mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one a)

theorem matches_integral
    (h : ∀ ℓ ∈ primes, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers P,
      (∀ a b, E i.val (P.prec T) a b → w.val.abv ((b:K)-a) ≤ w.val.abv ((ℓ:K)^(P.prec T))) ∧
      ∃ A : P.Target → O → O → 𝓞 K, ∀ l o v v' r, (ℓ : 𝓞 K)^(P.prec T) ∣
        (Readout.delta G S P.star l o v v' r -
          ∑ n, Readout.delta G S i.val l n v v' r * A l o n)) :
    Readout.Matches P T E primes G S := by
  intro ℓ hℓ w
  obtain ⟨i,he,A,ha⟩ := h ℓ hℓ w
  refine ⟨i,he,fun l o n => (A l o n:K),fun l o v v' r => ?_⟩
  have hh := abv_dvd w.val (ha l o v v' r)
  change w.val.abv (Readout.coefficient (_ - ∑ n,
    Readout.delta G S i.val l n v v' r * A l o n)) ≤ _ at hh
  rw [map_sub, map_sum] at hh
  simp only [map_mul] at hh
  exact hh

end IntegralMap

section Moving
variable [Fintype σ]
variable {x : P.I × P.Target → σ → ℤ}
variable {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {tag : V → MvPolynomial σ ℤ}
variable {G : Readout.Tags P (Mon σ J) V (𝓞 K)}
variable {S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K)}

/-- The joint coefficients of the two monomial tags and each row.
Only the target orders above j are padded with zeros. -/
def OnGrid (j : ℕ) (G : Readout.Tags P (Mon σ J) V (𝓞 K))
    (S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K))
    (f : MvPolynomial σ ℤ) (T : ℕ)
    (x : P.I × P.Target → σ → ℤ) (tag : V → MvPolynomial σ ℤ) : Prop :=
  ∀ i a l o u v r, Readout.probe G S i a l o u v r =
    if i = P.star ∧ j < o.val.degree then 0
    else (coupled I f T J J (fun t => x (i,t)) tag a l o u v r : 𝓞 K)

theorem OnGrid.target (hg : OnGrid j G S f T x tag) (a : Bool)
    (l : P.Target) (o : Mon σ J) (u v : V) (r : Row I) :
    Readout.probe G S P.star a l o u v r =
      (↑(pad J (coupled I f T J j (fun t => x (P.star,t)) tag a) l o u v r) : 𝓞 K) := by
  rw [hg, pad]
  by_cases h : o.val.degree ≤ j
  · rw [dite_eq_left h, ite_eq_right (fun e => h.not_gt e.2)]
    rfl
  · rw [dite_eq_right h, ite_eq_left ⟨rfl,lt_of_not_ge h⟩, Int.cast_zero]

theorem OnGrid.helper (hg : OnGrid j G S f T x tag) (i : Readout.Helpers P) (a : Bool)
    (l : P.Target) (o : Mon σ J) (u v : V) (r : Row I) :
    Readout.probe G S i.val a l o u v r =
      (coupled I f T J J (fun t => x (i.val,t)) tag a l o u v r : 𝓞 K) := by
  rw [hg, ite_eq_right (fun e => i.property e.1)]

theorem OnGrid.matches [NumberField K] (hg : OnGrid j G S f T x tag)
    (ht : j + P.prec T ≤ J+1)
    (h : ∀ ℓ ∈ primes, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers P,
      (∀ a b, E i.val (P.prec T) a b → w.val.abv ((b:K)-a) ≤ w.val.abv ((ℓ:K)^(P.prec T))) ∧
      ∀ l k, x (P.star,l) k ≡ x (i.val,l) k [ZMOD ℓ]) :
    Readout.Matches P T E primes G S := by
  refine matches_integral ?_
  intro ℓ hℓ w
  obtain ⟨i,he,hx⟩ := h ℓ hℓ w
  refine ⟨i, he, fun l o n => (↑(paddedShift J j (x (P.star,l)) (x (i.val,l)) n o) : 𝓞 K),
    fun l o u v r => ?_⟩
  have hd := pad_shift_dvd (x := fun t => x (P.star,t)) (y := fun t => x (i.val,t))
    (fun t k => Int.modEq_iff_dvd.mp (hx t k).symm) ht tag
    (fun _ => row I f T J false) (fun _ => row I f T J true) l o u v r
  have hmap := map_dvd (Int.castRingHom (𝓞 K)) hd
  simp only [Readout.delta, Pi.sub_apply, hg.target, hg.helper i, coupled]
  simpa only [map_pow, map_sub, map_sum, map_mul, map_natCast, Int.coe_castRingHom] using hmap

end Moving

end Consecutive.IntegerProbe
