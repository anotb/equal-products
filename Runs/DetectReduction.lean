module

public import Runs.DetectDecode
public import Runs.DecodeTransfer
public import Runs.GammaCertificate

/-!
# Simultaneous reduction of the coded labels

All ordinary equations specialize along any ring map. There are only
finitely many exceptional residue characteristics for each nonzero
algebraic entry, uniformly over choices of a reduction.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open Filter NumberField OAI.NumberTheory.ABC.Witt
open Consecutive.Realize

variable {R ι : Type} [CommRing R]

/-- The bound depends on one nonzero integer in the principal ideal. -/
theorem eventually_nonzero [IsDomain R] {u : R} (hu : u ≠ 0) (ha : IsAlgebraic ℤ u) :
    ∀ᶠ p : ℕ in atTop, ∀ {K : Type} [CommRing K] [CharP K p] (φ : R →+* K), φ u ≠ 0 := by
  obtain ⟨a,ha,hd⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hu)
  filter_upwards [eventually_gt_atTop a.natAbs] with p hp K _ _ φ h
  have hzero := map_dvd φ hd
  rw [h,zero_dvd_iff,algebraMap_int_eq, Int.coe_castRingHom] at hzero
  change φ (a:R) = 0 at hzero
  rw [map_intCast, CharP.intCast_eq_zero_iff K p] at hzero
  have hh : p ∣ a.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hzero)
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hh)

theorem eventually_base_nonzero [IsDomain R] [Algebra.IsIntegral ℤ R] [Finite ι]
    (m : ℕ) {u : ι → R} (hu : ∀ i, u i ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p (m+1) (ZMod p)),
      ∀ i, W.base (φ (u i)) ≠ 0 := by
  have h := Filter.eventually_all.mpr fun i =>
    eventually_nonzero (hu i) (Algebra.IsIntegral.isIntegral _).isAlgebraic
  filter_upwards [h] with p hp _ φ i
  exact hp i (W.base.comp φ)

variable {P : Params} {L J : ℕ} {len : Entry L J → ℕ}

/-- Conditions on the finite system of labels before reduction. -/
structure IntegralLabels (P : Params) (z : ι → Slot len → R) : Prop where
  unit : ∀ i, z i .unit ≠ 0
  eqs : ∀ i, Encoded P.k P.l P.b P.n P.m P.B₀ P.Bx P.Bθ (z i)

theorem IntegralLabels.eventually_labels [IsDomain R] [Algebra.IsIntegral ℤ R] [Finite ι]
    {z : ι → Slot len → R} (h : IntegralLabels P z) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p (m+1) (ZMod p)),
      Labels P (fun i => φ ∘ z i) := by
  filter_upwards [eventually_base_nonzero m (u:=fun i => z i .unit) h.unit] with p hp _ φ
  exact ⟨hp φ, fun i => (h.eqs i).map φ⟩

theorem integral_targets [CharZero R] {δ : ι → ℤ} {t : ι → Slot len → ℤ}
    (hP : Admissible P) (ht : ∀ i, Target P (δ i) (t i)) (hu : ∀ i, |δ i| ≤ P.k) :
    IntegralLabels P (fun i => Int.castRingHom R ∘ t i) := by
  refine ⟨fun i => ?_, fun i => ((ht i).encoded hP (hu i)).map (Int.castRingHom R)⟩
  exact Int.cast_ne_zero.mpr (ht i).unit_pos.ne'

theorem IntegralLabels.join {Λ : Type}
    {z : ι → Slot len → R} {t : Λ → Slot len → R}
    (h : IntegralLabels P t) (h' : IntegralLabels P z) : IntegralLabels P (Sum.elim t z) := by
  constructor
  · rintro (i|j)
    · exact h.unit i
    · exact h'.unit j
  · rintro (i|j)
    · exact h.eqs i
    · exact h'.eqs j

end Consecutive.Detect
