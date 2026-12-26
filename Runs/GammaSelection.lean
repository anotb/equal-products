module

public import Runs.GammaReady

@[expose] public section

/-! Finite-place matching and distinctness for the unscaled binomial labels. -/

noncomputable section

namespace Consecutive.Gamma.Groups

open NumberField Real Filter Consecutive.Fibre Consecutive.Realize
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Price
open OAI.NumberTheory.Transcendence.Arith (PPlace)

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d s N L J W : ℕ} {H B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}
    {K : Type} [Field K] [NumberField K]

theorem raw_injective (G : Groups K S d s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B)
    (T : ι → Slot len → ℤ) (hp : Admissible par) (hu : ∀ i, |δ i| ≤ (par.k : ℤ))
    (ht : ∀ i, Target par (δ i) (T i)) (hinj : Function.Injective δ)
    (i : Option G.Helpers) : Function.Injective (fun l => G.raw lifts T (i,l) .x) := by
  intro l l' h
  apply hinj
  cases i with
  | none =>
    change (T l .x : 𝓞 K) = (T l' .x : 𝓞 K) at h
    have he := Int.cast_injective h
    rw [(ht l).x_eq hp (hu l), (ht l').x_eq hp (hu l')] at he
    exact add_left_cancel he
  | some i =>
    simp only [raw, Lift.values_x] at h
    exact Int.cast_injective (add_left_cancel h)

variable {R : Tuning (Option (Slot len))} (fr : Frame R H d W S)
    (G : Groups K S d R.s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val R.s d N L J B)
    (T : ι → Slot len → ℤ)

theorem raw_tests (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (n : ℕ) :
    let P := fr.params G ι
    let x := G.raw lifts T
    ∀ ℓ ∈ S, ∀ w : PPlace K ℓ, ∃ i : Readout.Helpers P,
      (∀ a b, G.tests i.val (P.prec n) a b →
        w.val.abv ((b : K) - a) ≤ w.val.abv ((ℓ : K)^(P.prec n))) ∧
      ∀ l k, w.val.abv ((x (P.star,l) k : K) - x (i.val,l) k) ≤ w.val.abv (ℓ : K) := by
  intro P x ℓ hℓ w
  let p : S := ⟨ℓ,hℓ⟩
  obtain ⟨ρ,hρ⟩ := (G.place p).cover (G.split p) w
  let i : G.Helpers := ⟨p,ρ.hom,hρ⟩
  refine ⟨⟨some i, Option.some_ne_none _⟩, ?_, ?_⟩
  · intro a b h
    exact h w ρ rfl
  intro l k
  have hv := (lifts p l).raw_congr ρ (G.place p) hx (ht l) k
  change w.val.abv (((T l k : 𝓞 K) : K) -
    (((lifts p l).values (T l) (ρ.integers (G.place p).beta) k : 𝓞 K) : K)) ≤ _
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast, ← neg_sub, w.val.abv.map_neg]

  apply hv.trans
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero
    (show 2*R.s ≠ 0 by have := R.s_lo; omega)
  have hpow := w.val.abv_le_one ((ℓ : 𝓞 K)^b)
  rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_natCast] at hpow
  rw [hb, pow_succ, map_mul]
  exact mul_le_of_le_one_left (w.val.abv.nonneg _) hpow

end Consecutive.Gamma.Groups
