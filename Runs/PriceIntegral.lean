module

public import Runs.PriceRanks

/-! Integral models of the coupled helper and target stacks. The same
identities apply to the structural embedding into the number field
and to every residue homomorphism. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.Label Consecutive.Rank
open OAI.NumberTheory.Transcendence.MatrixApprox

namespace Integral

variable {K F G N X O α U δ H : Type} {n : ℕ} [CommRing K] [Field F]
variable [Fintype O]

abbrev Entry (n : ℕ) (N X O α U δ H : Type) :=
  Col N (Channels n X) O × Leg (Channels n α) (Channels n X) U (Channels n δ) H

def block (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X K) (Z : Probe N O U H K) :
    Entry n N X O α U δ H → K :=
  group (fun x => m ∘ x) (fun y => l ∘ y) (fun i => piKronecker (R i)) Z

def probeMap (φ : K →+* F) (Z : Probe N O U H K) : Probe N O U H F :=
  fun i o u v h => φ (Z i o u v h)

omit [Fintype O] in
theorem block_map (φ : K →+* F) (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X K) (Z : Probe N O U H K) :
    φ ∘ block m l R Z =
      block m l (fun i j => (R i j).map φ) (probeMap φ Z) := by
  funext ⟨⟨i,y,o⟩,⟨a,x,u,v,e⟩,r⟩
  simp only [block, group, Function.comp_apply, piKronecker_apply, probeMap]
  split <;> simp [map_prod]

theorem map_couple (φ : K →+* F) (W : N → Matrix (O × O) (U × U) K)
    (P : N → Matrix H O K) :
    probeMap φ (couple W P) =
      couple (fun i => (W i).map φ) (fun i => (P i).map φ) := by
  funext i o u v h
  simp [probeMap, couple, map_sum]

theorem map_coupled (φ : K →+* F) (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X K) (W : N → Matrix (O × O) (U × U) K)
    (P : N → Matrix H O K) :
    φ ∘ block m l R (couple W P) =
      coupled m l (fun i j => (R i j).map φ)
        (fun i => (W i).map φ) (fun i => (P i).map φ) := by
  rw [block_map, map_couple]
  rfl

theorem couple_sub (W : N → Matrix (O × O) (U × U) K) (P Q : N → Matrix H O K) :
    couple W P - couple W Q = couple W (P - Q) := by
  funext i o u v h
  simp [couple, mul_sub, Finset.sum_sub_distrib]

theorem map_difference (φ : K →+* F) (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X K) (W : N → Matrix (O × O) (U × U) K)
    (P Q : N → Matrix H O K) :
    φ ∘ block m l R (couple W P - couple W Q) =
      coupled m l (fun i j => (R i j).map φ)
        (fun i => (W i).map φ) (fun i => (P i).map φ - (Q i).map φ) := by
  rw [couple_sub, map_coupled]
  simp only [Pi.sub_apply, Matrix.map_sub (hf := φ.map_sub)]

def helper [DecidableEq G] (S : Finset G)
    (u : G → Entry n N X O α U δ H → K) :
    Block n G N X O α U δ H → K
  | (some (some i), z) => if i ∈ S then u i z else 0
  | _ => 0

def target (G : Type) (u : Entry n N X O α U δ H → K) :
    Block n G N X O α U δ H → K
  | (some none, z) => u z
  | _ => 0

omit [Fintype O] in
theorem map_helper [DecidableEq G] (φ : K →+* F) (S : Finset G)
    (u : G → Entry n N X O α U δ H → K) :
    φ ∘ helper S u = stack (fun i => φ ∘ u i) S 0 := by
  funext x
  rcases x with ⟨_ | (_ | i), z⟩ <;> simp [helper, stack, apply_ite]
  by_cases hi : i ∈ S <;> simp [hi]

omit [Fintype O] in
theorem map_target (G : Type) (φ : K →+* F)
    (u : Entry n N X O α U δ H → K) :
    φ ∘ target G u = spike G (φ ∘ u) := by
  funext x
  rcases x with ⟨_ | (_ | i), z⟩ <;> simp [target, spike]

end Integral

end Consecutive.Price
