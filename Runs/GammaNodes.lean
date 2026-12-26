module

public import Runs.GammaOffsets
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing

@[expose] public section

/-! Node matching and endpoint comparison with a common permutation on the integer
labels. No injectivity of the evaluations in the target ring is needed. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport NumberField
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {δ ε : ℝ}

theorem match_pairs {B C : Type} {h h' : ι → B} {p p' : κ → C}
    (hh : Match h h' δ) (hp : Match p p' ε) :
    Match (fun a : ι × κ => (h a.1, p a.2)) (fun a => (h' a.1, p' a.2)) (δ + ε) := by
  classical
  obtain ⟨e, he⟩ := hh
  obtain ⟨f, hf⟩ := hp
  let b (i : ι) := h i ≠ h' (e i)
  let c (k : κ) := p k ≠ p' (f k)
  let B' := {i // b i}
  let C' := {k // c k}
  refine ⟨e.prodCongr f, ?_⟩
  have hinj : Nat.card {a : ι × κ //
        (h a.1, p a.2) ≠ (h' ((e.prodCongr f) a).1, p' ((e.prodCongr f) a).2)} ≤
      Nat.card {a : ι × κ // b a.1 ∨ c a.2} := by
    apply Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
    intro a ha
    by_contra! hn
    exact ha (Prod.ext (not_ne_iff.mp hn.1) (not_ne_iff.mp hn.2))
  have hb : Nat.card {a : ι × κ // b a.1 ∨ c a.2} ≤
      Nat.card (B' × κ) + Nat.card (ι × C') := by
    let ef : {a : ι × κ // b a.1} ≃ B' × κ :=
      ⟨fun a => (⟨a.val.1, a.property⟩, a.val.2), fun a => ⟨(a.1.val,a.2), a.1.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    let eg : {a : ι × κ // c a.2} ≃ ι × C' :=
      ⟨fun a => (a.val.1, ⟨a.val.2, a.property⟩), fun a => ⟨(a.1,a.2.val), a.2.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← Nat.card_congr ef, ← Nat.card_congr eg]
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_or (fun a : ι × κ => b a.1) (fun a => c a.2)
  apply (Nat.cast_le.mpr (hinj.trans hb)).trans
  rw [Nat.cast_add, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    Nat.card_eq_fintype_card (α := ι), Nat.card_eq_fintype_card (α := κ),
    Fintype.card_prod, Nat.cast_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (Fintype.card κ)))
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (Fintype.card ι)))).trans (le_of_eq (by ring))

variable {s m ν : ℕ} {R : Type} [CommRing R]

def labels (h : ι → G s ℤ) (p : κ → ℤ[X]) (a : ι × κ) : G s ℤ × ℤ[X] :=
  (h a.1, p a.2)

/-- Realize a pair of integer labels in the target ring, at a fixed point. -/
def realize (f : ℤ →+* R) (Q : ℤ[X]) (x : R) (a : G s ℤ × ℤ[X]) : G s R :=
  Unitriangular.map f a.1 * mask s ((a.2 + Q).map f) x

def points (f : ℤ →+* R) (h : ι → G s ℤ) (p : κ → ℤ[X]) (Q : ℤ[X]) (x : R) :
    ι × κ → G s R := realize f Q x ∘ labels h p

theorem nodeEquiv_apply (Q : ℤ[X]) (t : ℤ) (a : G s ℤ × ℤ[X]) :
    nodeEquiv s Q t a = (a.1 * block s t, offset Q t a.2) := rfl

omit [Fintype ι] [Fintype κ] in
theorem points_node (f : ℤ →+* R) (Q : ℤ[X]) (h : ι → G s ℤ) (p : κ → ℤ[X])
    (j : ℕ) (x : R) :
    points f h p Q (x + j) =
      realize f Q x ∘ (nodeEquiv s Q (j : ℤ)) ∘ labels h p := by
  funext a
  simp only [points, realize, Function.comp_apply, nodeEquiv_apply, labels]
  simpa only [map_natCast] using node_map_identity f (h a.1) Q (p a.2) (j : ℤ) x

theorem node_match {h : ι → G s ℤ} {p : κ → ℤ[X]} {Q : ℤ[X]} {j : ℕ}
    (hh : Match (fun i => h i * block s (j : ℤ)) h δ)
    (hp : Match (fun k => offset Q (j : ℤ) (p k)) p ε) :
    Match ((nodeEquiv s Q (j : ℤ)) ∘ labels h p) (labels h p) (δ + ε) := by
  have hm := match_pairs hh hp
  unfold labels
  simpa only [Function.comp_def, nodeEquiv_apply] using hm

/-- The permutation is chosen on integral labels, before evaluating the masks. -/
theorem simultaneous_node_match (f : ℤ →+* R) {h : ι → G s ℤ} {p : κ → ℤ[X]}
    {Q : ℤ[X]} {j : ℕ} (hm : Match ((nodeEquiv s Q (j : ℤ)) ∘ labels h p) (labels h p) δ) :
    ∃ e : Equiv.Perm (ι × κ), (Nat.card {a //
      ∃ x : R, points f h p Q (x + j) a ≠ points f h p Q x (e a)} : ℝ) ≤
        δ * Fintype.card (ι × κ) := by
  obtain ⟨e, he⟩ := hm
  refine ⟨e, (Nat.cast_le.mpr ?_).trans he⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  rintro a ⟨x, hne⟩ ha
  rw [points_node] at hne
  exact hne (congrArg (realize f Q x) ha)

end Consecutive.Gamma
