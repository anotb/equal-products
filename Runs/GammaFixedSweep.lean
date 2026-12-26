module

public import Runs.GammaSweep
public import Runs.GammaFixed
public import Runs.GammaPacket

@[expose] public section

/-! Congruence survives the two permutations surrounding each sweep. -/

noncomputable section

namespace Consecutive.Gamma.Correction

open Polynomial NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.ABC.Transport.Hermite
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)

variable {s t N q m ν b M : ℕ} [NeZero t] {K R : Type} [Field K] [CommRing R]
    [Algebra (𝓞 K) R] {φ : 𝓞 K →+* ZMod M} {P : Family s t}
    {cost loss δ ε : ℝ} {f : ℤ →+* R} {η : R}

/-- Uniform congruence-preserving layers at every integral polynomial in the box. -/
def FixedLines (φ : 𝓞 K →+* ZMod M) (P : Family s t) (f : ℤ →+* R) (η : R)
    (N m ν : ℕ) (cost loss : ℝ) : Prop :=
  ∀ U : ℤ[X], U.natDegree ≤ N →
    FixedRide φ P (fun j : Slot m ν => mask s (U.map f) (j.1.val : R))
      (fun j => mask s (U.map f) (η + j.1.val)) cost loss

theorem fixed_lines [NeZero M] [Nontrivial (ZMod M)] [NeZero s]
    {S : Shape s t} {a σ H : ℝ} (fit : Fits s a σ q (N+s) m ν) (hν : 0 < ν)
    (str : Families.Strong S P a q) (f : ℤ →+* R)
    {x : 𝓞 K} (hφ : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det)
    (hH : 0 ≤ H) (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp H) :
    FixedLines φ P f (algebraMap (𝓞 K) R x) N m ν (layerCost m ν M H) (layerLoss s ν b a σ) := by
  intro U hU
  have hd : (U.map f).natDegree ≤ N := natDegree_map_le.trans hU
  have hg := horizontal_of_degree S (U.map f) hd
  have hneg : (φ (-x)) ^ b = 0 := by rw [map_neg, neg_pow, hφ, mul_zero]
  refine ⟨?_, ?_⟩
  · simpa only [eval_curve] using FixedTrip.mk
      (corrected_good fit hν P str hg φ hφ hunit hH hx) (corrected_map φ hφ hunit)
  · have back := FixedTrip.mk (corrected_good fit hν P str
      (hg.translate (algebraMap (𝓞 K) R x)) φ hneg hunit hH
      (fun v => by simpa [← v.norm_embedding_eq] using hx v))
      (corrected_map φ hneg hunit)
    simpa only [eval_taylor_curve, eval_curve, map_neg,
      ← add_comm (algebraMap (𝓞 K) R x), add_neg_cancel_left] using back

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {h : ι → G s ℤ} {p : κ → ℤ[X]} {Q : ℤ[X]}

/-- The common permutation is chosen before evaluating at 0 and η. -/
theorem fixed_sweep (lines : FixedLines φ P f η N m ν cost loss)
    (hQ : Q.natDegree ≤ N) (hp : ∀ k, (p k).natDegree ≤ N)
    (hm : ∀ j : Fin m, Match (nodeEquiv s Q (j.val : ℤ) ∘ labels h p) (labels h p) δ) :
    FixedRide φ P (repeated m ν (points f h p Q 0)) (repeated m ν (points f h p Q η))
      cost (2 * δ + loss) := by
  have hm' (j : Fin m) := simultaneous_node_match f (j := j.val)
    (h := h) (p := p) (Q := Q) (δ := δ) (hm j)
  choose e he using hm'
  let E : Equiv.Perm ((ι × κ) × Slot m ν) := Equiv.prodCongrLeft fun j => e j.1
  have start (x : R) : FixedRide φ P (samples m ν f h p Q x)
      (repeated m ν (points f h p Q x) ∘ E) 0 δ := by
    apply FixedRide.columns
    intro j
    apply FixedRide.agree
    apply (Nat.cast_le.mpr _).trans (he j.1)
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ hne => ⟨x, hne⟩)).injective
  have along : FixedRide φ P (samples m ν f h p Q 0) (samples m ν f h p Q η) cost loss := by
    apply FixedRide.batch
    intro u
    have line := lines _ (natDegree_add_le_of_degree_le (hp u.2) hQ)
    simpa only [samples, zero_add, points, Function.comp_apply, labels, realize] using
      line.translate (Unitriangular.map f (h u.1))
  have both := (((start 0).symm.trans along).trans (start η)).reindex E.symm
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at both
  exact both.mono (le_of_eq (by ring)) (le_of_eq (by ring))

/-- The expanded input masks. The same list is used at both ends. -/
def input (m ν : ℕ) (f : ℤ →+* R) (h : ι → G s ℤ) (κ : Type) :
    (ι × κ) × Slot m ν → G s R := fun a => Unitriangular.map f (h a.1.1)

theorem fixed_diagram [NeZero s] {c : R}
    (lines : FixedLines φ P f η N m ν cost loss)
    (h0 : X ^ s ∣ Q) (hx : (X - C η) ^ s ∣ Q.map f - C c)
    (hQ : Q.natDegree ≤ N) (hp : ∀ k, (p k).natDegree ≤ N)
    (hinit : ∀ k, Match (fun i => h i * mask s (p k) 0) h ε)
    (hm : ∀ U : ℤ[X], U = Q ∨ U = 0 → ∀ j : Fin m,
      Match (nodeEquiv s U (j.val : ℤ) ∘ labels h p) (labels h p) δ) :
    FixedRide φ P (input m ν f h κ)
      (central s ((-(s.factorial : R)) ^ (s-1) * c) * input m ν f h κ ·)
      (2 * cost) (2 * ε + 2 * (2 * δ + loss)) := by
  choose e he using hinit
  let E : Equiv.Perm ((ι × κ) × Slot m ν) :=
    (Equiv.prodCongrLeft e).prodCongr (Equiv.refl _)
  have first : FixedRide φ P (repeated m ν (points f h p 0 0)) (input m ν f h κ ∘ E) 0 ε := by
    apply FixedRide.columns
    intro j
    apply FixedRide.columns
    intro k
    apply FixedRide.agree
    apply (Nat.cast_le.mpr _).trans (he k)
    refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
    intro i hne heq
    apply hne
    have eh := congrArg (Unitriangular.map f) heq
    simpa only [repeated, points, Function.comp_apply, realize, labels, add_zero, map_mul,
      mask_map, map_zero, input, E, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.prodCongrLeft_apply] using eh
  have forward := fixed_sweep lines hQ hp (hm Q (Or.inl rfl))
  have back := fixed_sweep lines (show (0 : ℤ[X]).natDegree ≤ N by simp) hp (hm 0 (Or.inr rfl))
  obtain ⟨e0, eη⟩ := points_endpoints f h p h0 hx
  rw [e0, eη] at forward
  have back' := (back.symm.trans first).translate (central s ((-(s.factorial : R)) ^ (s-1) * c))
  have all := ((first.symm.trans forward).trans back').reindex E.symm
  change FixedRide φ P ((input m ν f h κ ∘ E) ∘ E.symm)
    (((central s ((-(s.factorial : R)) ^ (s-1) * c) * input m ν f h κ ·) ∘ E) ∘ E.symm) _ _ at all
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at all
  exact all.mono (le_of_eq (by ring)) (le_of_eq (by ring))

end Consecutive.Gamma.Correction
