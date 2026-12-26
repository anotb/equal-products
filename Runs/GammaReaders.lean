module

public import Runs.GammaGroups

@[expose] public section

/-! Simultaneous matrix and coordinate congruences on the common field.
The helper chosen at a finite place is the same for every entry and target. -/

noncomputable section

namespace Consecutive.Gamma.Groups

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.Arith (PPlace FinPlace)

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    [primes : ∀ p : S, Fact p.val.Prime] {d s W b : ℕ}
    (G : Groups K S d s)

/-- One common embedding controls all columns, at any place dividing the modulus. -/
theorem select (w : FinPlace K) (hw : w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1) :
    ∃ (i : G.Helpers) (v : PPlace K i.1.val) (ρ : Assigned (G.z i.1) v),
      v.val = w ∧ ρ.hom = i.2.val ∧
      w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) = w.abv ((i.1.val : K)^b) := by
  obtain ⟨hp, he⟩ := local_modulus w (fun p hp => (primes ⟨p,hp⟩).out) hw
  let p : S := ⟨w.resPrime.val, hp⟩
  let v : PPlace K p.val := ⟨w, rfl⟩
  obtain ⟨ρ, hρ⟩ := (G.place p).cover (G.split p) v
  exact ⟨⟨p, ⟨ρ.hom, hρ⟩⟩, v, ρ, rfl, rfl, he⟩

variable {Axis : Type} [Fintype Axis] (P : ProbeParameters) (hs : P.s = s)
    (lo : ∀ p : S, exp (4 * P.X) * d ≤ p.val) (hi : ∀ p : S, p.val ≤ W)
    (w : Network.Window P d W)
    (T : P.Target → Axis → ℤ) (U : S → P.Target → Axis → ℤ[X])
    (room : Room P Axis) (hT : ∀ l a, |(T l a : ℝ)| ≤ exp (2 * P.H / P.K))
    (hd : ∀ p l a, (U p l a).natDegree ≤ d)
    (hm : ∀ p l a, (mass (U p l a) : ℝ) ≤ exp (span P 391))
    (hr : ∀ p l a, (p.val : ℤ) ^ (2*s) ∣ (U p l a).eval G.x - T l a)

include room hT hd hm hr in
theorem coordinates :
    Coordinates (G.params P hs lo hi w) d W T (G.labels T U) G.tests := by
  refine ⟨⟨room.target, room.helper⟩, ⟨w.positive, w.large, w.budget⟩, ?_, ?_, hT, ?_, ?_⟩
  · rintro (_|i) h
    · exact (h rfl).elim
    · exact lo i.1
  · rintro (_|i) h
    · exact (h rfl).elim
    · exact hi i.1
  · intro l a
    rfl
  · rintro (_|i) h _ l
    · exact (h rfl).elim
    · let p := i.1
      refine ⟨G.x, G.c p, G.u p, G.k p, G.z p, G.place p,
        i.2.val.toRingHom, U p l, hd p l, hm p l, ?_, ?_, ?_⟩
      · intro a
        have dv := dvd_trans (pow_dvd_pow (p.val : ℤ) (show s ≤ 2*s by omega)) (hr p l a)
        exact (dvd_sub_comm.mp dv)
      · intro a
        rw [map_coordinate]
        rfl
      · intro b y z he
        exact tests_of_red i.2.val y z he

include room hT hd hm hr in
/-- The product comparison uses one helper i at each place. Both the
transport matrices and the raw coordinates refer to that same i. -/
theorem readers (A : Signing (G.params P hs lo hi w) Axis) :
    let P' := G.params P hs lo hi w
    ∃ e : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ r : Readers P' n (A.encode (G.labels T U)) G.tests, Fintype.card r.b.D ≤ n^e ∧
      ∀ v : FinPlace K, v.abv ((↑(∏ p ∈ S, (p : ℤ)^(P.prec n)) : K)) < 1 →
      ∃ i : G.Helpers,
        (∀ j x y, v.abv (((r.A.total P'.star j x y : 𝓞 K) : K) -
          ((r.A.total (some i) j x y : 𝓞 K) : K)) ≤
          v.abv ((↑(∏ p ∈ S, (p : ℤ)^(P.prec n)) : K))) ∧
        (∀ l a, v.abv (((G.labels T U (some i,l) a : 𝓞 K) : K) - (T l a : K)) ≤
          v.abv ((i.1.val : K)^(2*s))) ∧
        v.abv ((↑(scaleAt (fibrePolynomial ℤ d (G.c i.1)) (G.u i.1) (G.k i.1)
          i.1.val s (G.root i)) : K)) = 1 := by
  intro P'
  obtain ⟨e, he⟩ := Coordinates.readers A (G.coordinates P hs lo hi w T U room hT hd hm hr)
  refine ⟨e, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨r, hsiz⟩ := hn
  refine ⟨r, hsiz, ?_⟩
  intro v hv
  obtain ⟨i, u, ρ, hu, hiρ, hprec⟩ := G.select v hv
  subst v
  have hroot : G.root i = ρ.integers (G.place i.1).beta := by
    unfold root Realization.integers
    rw [hiρ]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j x y
    rw [hprec]
    have h := r.cong (some i) (by exact Option.some_ne_none _) j x y
    exact h u ρ hiρ
  · intro l a
    rw [labels, hroot]
    exact Assigned.coordinate_congr ρ (G.place i.1) (hr i.1 l a)
  · rw [hroot]
    exact Assigned.scale_norm ρ (G.place i.1)

end Consecutive.Gamma.Groups
