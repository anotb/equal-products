module

public import Runs.LabelCoordinates
public import Runs.LabelIntegral
public import Runs.DecodeFibres

/-! Combine interpolation and readout for the same family of probes.
The tag and row changes are independent, constant over the whole family. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Decode

variable {σ Z V K V' N C F U O R R' : Type} [Field K]
  {q j k : ℕ}

structure Tested [Fintype C] [Fintype F] [Fintype O] [Fintype V] [Fintype R]
    (W : Supply C F V R K) (Q U : Type) (z : Probe N O V R K) : Prop where
  span : W.spans z
  read : ∃ S : Reader N Q U O V R K, S.good z

variable [Fintype C] [Fintype F] [Fintype V] [Fintype R] [Finite σ]
  {w : V → MvPolynomial σ K} {d : C → V → K} {h : C → MvPolynomial σ K}
  {x : N → σ → K} {r : N → R → MvPolynomial σ K}
  {b : F → R → V → K}

/-- The upper and lower statements use the same atomic probe. -/
theorem tested [CharZero K] (s : Scheme σ U q j) (ht : Triple w d h)
    (hr : Represent w b r) (hw : Select j x (fun _ => w) s.first)
    (hord : StackBound.HasLeftInv (ordinary j x r)) :
    Tested (supply d b) (Fin q) U (jetProbe j x w r) :=
  ⟨ht.span hr j x,build_reader s hw hord⟩

theorem lower_more [CharZero K] (s : Scheme σ U q j)
    (hw : Select j x (fun _ => w) s.first)
    (hord : StackBound.HasLeftInv (ordinary j x r)) (hj : j ≤ k) :
    ∃ S : Reader N (Fin q) U (Mon σ k) V R K, S.good (jetProbe k x w r) := by
  obtain ⟨S,hS⟩ := build_reader s hw hord
  let g : Mon σ j → Mon σ k := fun o => ⟨o.val,o.le.trans hj⟩
  exact ⟨S.lift g,hS.lift g (fun _ _ _ _ _ => rfl)⟩

theorem tested_more [CharZero K] (s : Scheme σ U q j) (ht : Triple w d h)
    (hr : Represent w b r) (hw : Select j x (fun _ => w) s.first)
    (hord : StackBound.HasLeftInv (ordinary j x r)) (hj : j ≤ k) :
    Tested (supply d b) (Fin q) U (jetProbe k x w r) :=
  ⟨ht.span hr k x, lower_more s hw hord hj⟩

omit [Finite σ] in
theorem invert_basis [Fintype V'] [DecidableEq V]
    {E : Matrix V' V K} {D : Matrix V V' K} (hi : D * E = 1) (w : V → MvPolynomial σ K) :
    w = extend D (extend E w) := by
  funext i
  change w i = lin (D i) (fun v => lin (E v) w)
  rw [← lin_lin (D i) E w]
  have he : (fun l => ∑ v, D i v * E v l) = (fun l => if i = l then (1:K) else 0) := by
    funext l
    rw [← Matrix.mul_apply,hi,Matrix.one_apply]
  rw [he]
  simp [lin, apply_ite]

def basisRows (D : Matrix V V' K)
    (G : Matrix R' R K) (b : F → R → V → K) : F → R' → V' → K :=
  fun u t v' => ∑ v, (∑ i, G t i * b u i v) * D v v'

theorem tested_basis [CharZero K] [Fintype V'] [Fintype R']
    [DecidableEq V] [DecidableEq R]
    {E : Matrix V' V K} {D : Matrix V V' K} {G : Matrix R' R K} {G' : Matrix R R' K}
    (hi : D * E = 1) (hg : G' * G = 1)
    (s : Scheme σ U q j) (ht : Triple w d h)
    (hr : Represent w b r) (hw : Select j x (fun _ => w) s.first)
    (hord : StackBound.HasLeftInv (ordinary j x r)) (hj : j ≤ k) :
    Tested (supply (evalExt E d) (basisRows D G b)) (Fin q) U
      (jetProbe k x (extend E w) (fun n => change G (r n))) := by
  have hE := invert_basis hi w
  exact tested_more s (ht.extend_basis E) ((hr.rows G).basis _ D hE)
    (hw.basis D (fun _ => hE)) (change_full hg hord) hj

omit [Finite σ] in
lemma Triple.axis (X : MvPolynomial σ K)
    {c : Fin (3*q) → K} (hc : Function.Injective c) :
    Triple (fun v : Fin q => X ^ v.val) (fun j v => c j ^ v.val)
      (interpolant c (fun i => X ^ i.val)) := by
  constructor
  intro i j l
  have he : i.val + j.val + l.val < 3*q := by omega
  simpa only [← pow_add] using
    (interpolate hc (fun i => X ^ i.val) ⟨_,he⟩).symm

theorem Tested.padded {W : Supply C F V R K}
    (hs : Tested W (Fin q) U (jetProbe j x w r)) (hj : j ≤ k) :
    Tested W (Fin q) U (pad j (jetProbe k x w r)) := by
  obtain ⟨S,hS⟩ := hs.read
  exact ⟨padded_span hs.span,padded_reader hS hj⟩

end Consecutive.Label
