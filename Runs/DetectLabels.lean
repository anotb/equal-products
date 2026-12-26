module

public import Runs.DetectSetup

/-!
# A fixed-length detector for any family of auxiliary centers

The target labels are integer tuples in the original variables. The
other labels are subject only to the center equations and a unit
condition in the Witt ring. All sufficiently large primes work.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Consecutive.Final

variable {Λ ι K : Type} [Field K] [Fintype K] [Fintype Λ]
  {p m A C₀ W₀ N L J : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {P : Params} {len : Entry L J → ℕ} {wx wy ω Δ g rs qs R : ℝ}
  {δ : Λ → ℤ} {T : Λ → Slot len → ℤ}
  {z : ι → Slot len → W p (m+1) K} {target : Λ → ι}

/-- The arithmetic assumptions that may be checked separately at each
auxiliary point. -/
structure Labels (P : Params) (z : ι → Slot len → W p (m+1) K) : Prop where
  unit : ∀ i, W.base (z i .unit) ≠ 0
  eqs : ∀ i, Encoded P.k P.l P.b P.n P.m P.B₀ P.Bx P.Bθ (z i)

omit [Fintype Λ] [Fintype K] [PerfectRing K p] in
theorem target_labels (hP : Admissible P) (hT : ∀ a, Target P (δ a) (T a))
    (hδ : ∀ a, |δ a| ≤ P.k) (hp : 4*P.k+1 < p) :
    Labels P (fun a => castLabel p m K (T a)) :=
  ⟨fun a => castLabel_unit (hT a) hp, fun a => castLabel_encoded (hT a) hP (hδ a)⟩

omit [Fintype Λ] [Fintype K] [PerfectRing K p] [CharP K p] in
theorem Labels.join {z' : Λ → Slot len → W p (m+1) K}
    (h : Labels P z') (h' : Labels P z) : Labels P (Sum.elim z' z) := by
  constructor
  · rintro (i|j)
    · exact h.unit i
    · exact h'.unit j
  · rintro (i|j)
    · exact h.eqs i
    · exact h'.eqs j

theorem FixedSetup.pair (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (hT : ∀ a, Target P (δ a) (T a)) (hδ : ∀ a, |δ a| ≤ P.k)
    (hp : primeFloor P L (Fintype.card Λ) < p)
    (hz : ∀ a, z (target a) = castLabel p m K (T a))
    (hc : Labels P z) :
    let v := slotWeight len wx ω
    let Γ := fixedΓ P wx wy Δ
    let c := fixedC P A C₀ W₀ N R
    let q := ordinaryMultiplier K P len
    Deg v c q ∧
      ∃ F G, Pair v (Set.range z) (z ∘ target) q (Γ-8*g) c c c F G := by
  unfold primeFloor at hp
  have hpK : Fintype.card Λ < Fintype.card K := by
    have hle := Fintype.card_le_of_injective _ (cast_fin_injective (K:=K) (le_refl p))
    rw [Fintype.card_fin] at hle
    omega
  have htar (i : Λ) :
      decode ((z ∘ target) i) = WittGrid.target p m K P.x P.y P.k P.l P.b₀ P.B₀ (δ i) := by
    rw [Function.comp_apply,hz]
    exact castLabel_decode (hT i)
  have hu (u) (hu : u ∈ Set.range z) : W.base (u .unit) ≠ 0 := by
    obtain ⟨i,rfl⟩ := hu
    exact hc.unit i
  have he (u) (hu : u ∈ Set.range z) :
      Encoded P.k P.l P.b P.n P.m P.B₀ P.Bx P.Bθ u := by
    obtain ⟨i,rfl⟩ := hu
    exact hc.eqs i
  have hdet := h.packets.pair h.large h.degree h.leading h.adm.large h.adm.y h.adm.clearing
    (by omega : 20*P.k < p) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega : L*P.Bx < p) h.tableX h.tableθ h.x_pos.le h.ω_pos.le h.rem h.quot hpK
    (fun i => abs_le.mp (hδ i)) htar (fun i => Set.mem_range_self (target i)) hu he
  obtain ⟨_,_,hd,hb⟩ := h.budget.output (C:=C₀) hdet
  unfold ordinaryMultiplier
  rw [← fixedFactor_mul]
  exact ⟨hd.mono h.cost_le,hb⟩

end Consecutive.Detect
