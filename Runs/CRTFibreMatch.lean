module

public import Runs.CRTBinomial

/-!
# The fixed-length local readout

The shift and the proof of divisibility use the individual valuation
ring at each place. A different helper may be used at every place
above the same rational prime.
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

/-- The padded formula expected of the two integral factors of the
joint binomial Taylor coefficients. -/
def OnFibre (j : ℕ) (G : Readout.Tags P (Mon σ J) (Fin L) (𝓞 K))
    (S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K))
    (q : σ) (B N T n b m : ℕ) (D Y : MvPolynomial σ ℤ)
    (x : P.I × P.Target → σ → 𝓞 K) : Prop :=
  ∀ i a l o u v r, (Readout.probe G S i a l o u v r : K) =
    if i = P.star ∧ j < o.val.degree then 0
    else entry K q B N T J n b m D Y (Readout.coefficient ∘ x (i,l)) a u v r o

theorem OnFibre.target
    (hg : OnFibre j G S q B N T n b m D Y x)
    (a : Bool) (l : P.Target) (o : Mon σ J) (u v : Fin L) (r : Row I) :
    Readout.coefficient (Readout.probe G S P.star a l o u v r) =
      if j < o.val.degree then 0 else
        entry K q B N T J n b m D Y (Readout.coefficient ∘ x (P.star,l)) a u v r o := by
  simpa only [true_and] using hg P.star a l o u v r

theorem OnFibre.helper
    (hg : OnFibre j G S q B N T n b m D Y x) (i : Readout.Helpers P)
    (a : Bool) (l : P.Target) (o : Mon σ J) (u v : Fin L) (r : Row I) :
    Readout.coefficient (Readout.probe G S i.val a l o u v r) =
      entry K q B N T J n b m D Y (Readout.coefficient ∘ x (i.val,l)) a u v r o := by
  simpa only [i.property, false_and, ite_false] using hg i.val a l o u v r

variable [NumberField K]
variable {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ}

theorem OnFibre.matches
    (hg : OnFibre j G S q B N T n b m D Y x)
    (ht : j + P.prec T ≤ J + 1) (hn : n ≤ N) (hT : 0 < T)
    (hi : ∀ t, ∀ k ∈ I t, k q < N*T) (hu : L ≤ N*T)
    (hN : ∀ ℓ ∈ primes, N < ℓ)
    (h : ∀ ℓ ∈ primes, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers P,
      (∀ a b, E i.val (P.prec T) a b → w.val.abv ((b:K)-a) ≤ w.val.abv ((ℓ:K)^(P.prec T))) ∧
      ∀ l k, w.val.abv ((x (P.star,l) k : K) - x (i.val,l) k) ≤ w.val.abv (ℓ:K)) :
    Readout.Matches P T E primes G S := by
  intro ℓ hℓ w
  obtain ⟨i,he,hx⟩ := h ℓ hℓ w
  refine ⟨i, he, fun l => change w.val j J (x (P.star,l)) (x (i.val,l)), ?_⟩
  intro l o u v r
  change w.val.abv (Readout.coefficient (Readout.delta G S P.star l o u v r) - _) ≤ _
  simp only [Integral.applyCols, Integral.probeMap, Readout.delta, Pi.sub_apply,
    map_sub, hg.target, hg.helper i, sub_mul, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, sub_eq_add_neg]
  have hw : IsNonarchimedean w.val.abv := Place.isNonarchimedean (.fin w.val) (by simp)
  refine (hw _ _).trans (max_le ?_ ?_)
  · exact one_column w (hN ℓ hℓ) (hx l) ht hn hT hi hu o false u v r
  · rw [map_neg_eq_map]
    exact one_column w (hN ℓ hℓ) (hx l) ht hn hT hi hu o true u v r

end Binomial

end Consecutive.IntegerProbe
