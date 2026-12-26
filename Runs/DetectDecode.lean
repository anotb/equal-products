module

public import Runs.DetectLabels
public import Runs.DecodeFromPair

/-!
# Simultaneous amplified certificate for the normalized interval pair

This joins the actual Witt detector to the ordinary binomial probes. There
is one selector in the X coordinate, a common polynomial decoder, full
ordinary Taylor order at the helpers, and a homogeneous lift of every
Witt label.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Consecutive.Final
open OAI.NumberTheory.ABC.Split (center)

variable {Λ ι K : Type} [Field K] [Fintype K] [Fintype Λ]
  {p m A C₀ W₀ N L J : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {P : Params} {len : Entry L J → ℕ} {wx wy ω Δ g rs qs R : ℝ}
  {δ : Λ → ℤ} {t : Λ → Slot len → ℤ}
  {z : ι → Slot len → W p (m+1) K} {target : Λ → ι}
  {sep ρ : ℝ} {T J₀ U : ℕ}

namespace FixedSetup

variable (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
include h

theorem row_lt
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx)
    (hT : 0 < T) (a : Bool) {i : Slot len →₀ ℕ}
    (hi : i ∈ Decode.sets h.slot_pos (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) T a) :
    i .x < U*T := by
  have hΓ := (le_add_of_nonneg_right h.budget.saving.le).trans h.cost_le
  have hw := (nsmul_le_weight (fun j => (h.slot_pos j).le) i Slot.x).trans
    (((Decode.mem_rowset h.slot_pos).mp hi).trans (plan.budget_le hΓ T a))
  rw [nsmul_eq_mul] at hw
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply (mul_lt_mul_iff_left₀ h.x_pos).mp
  rw [mul_right_comm]
  exact hw.trans_lt (mul_lt_mul_of_pos_right hU (Nat.cast_pos.mpr hT))

theorem decoder [DecidableEq Λ]
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hp : primeFloor P L (Fintype.card Λ) < p)
    (hz : ∀ i, z (target i) = castLabel p m K (t i))
    (hc : Labels P z)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hf : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hUp : U < p)
    {μ : ι → W p (m+1) K} (hμ : ∀ i, W.base (μ i) ≠ 0) (hone : ∀ i, μ (target i) = 1) :
    let Γ := fixedΓ P wx wy Δ
    let c := fixedC P A C₀ W₀ N R
    Decode.SimCert (fun i => Decode.lift (μ i) (z i))
      (fun i => Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (Decode.sets h.slot_pos Γ g c T)
        (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (center (z i)))
      false target ((((m:ℝ)+3)*(c+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  obtain ⟨hd,F,G,hpair⟩ := h.pair ht hδ hp hz hc
  have hT' : 0 < T := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hT
    exact one_pos.not_ge hT
  unfold primeFloor at hp
  have hsep' : Decode.Separated (fun i => center (z (target i))) (slotWeight len wx ω) sep := by
    simp_rw [hz]
    exact (separated_target m wx ω h.x_pos.le h.adm ht hδ hinj (by omega : P.x+P.k < p)).mono hsep
  have hB : (P.B₀:K) ≠ 0 := nonzero_dvd_factorial K (Nat.dvd_factorial h.adm.clearing le_rfl)
    (by omega : P.B₀ < p)
  exact Decode.fixed_from_pair plan h.slot_pos h.slot_le hT hf hj hd
    (Set.mem_range_self) hpair hsep' hμ hone hB (factorial_nonzero K hUp)
    (fun a _ hi => h.row_lt plan hU hT' a hi)

end FixedSetup

end Consecutive.Detect
