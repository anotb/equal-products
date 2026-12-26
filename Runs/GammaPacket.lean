module

public import Runs.GammaLeakage
public import Runs.GammaCost
public import OAI.NumberTheory.ABC.Transport.HermiteLeakage
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-! A finite corrected Hermite layer for a horizontal polynomial curve.
The reduction is tested on the actual integral matrix, using OAI's
Hermite.Line.rank_bound and HorizontalPacket.Supports. -/

noncomputable section

namespace Consecutive.Gamma.Correction

open Polynomial NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Transport.Hermite
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

variable {s t D q m ν b M p : ℕ} {a σ : ℝ} {S : Shape s t}

/-- Numerical inequalities for the Hermite rank estimate. -/
structure Fits (s : ℕ) (a σ : ℝ) (q D m ν : ℕ) : Prop where
  pos : 0 < σ
  small : σ ≤ a / (2 * (s : ℝ)^3)
  large : (s : ℝ)^3 ≤ σ * q
  orders : (ν : ℝ) ≤ σ * q
  degree : D * (4 * (s : ℝ)^2 * q) ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν)

/-- OAI's standard choice of node count and multiplicity, with a concrete
lower bound on q. -/
theorem fits_standard (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1/4) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq : (s : ℝ)^3 ≤ σ * q) (D : ℕ) :
    Fits s a σ q D (Hermite.nodes σ D) (Hermite.copies σ q) ∧ 0 < Hermite.copies σ q := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hq1 : 1 ≤ σ * q :=
    (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hs')).trans hq
  have hm : 2 * D / σ^2 ≤ Hermite.nodes σ D := Nat.le_ceil _
  have hν : σ * q / 2 ≤ Hermite.copies σ q := (Nat.div_two_lt_floor hq1).le
  refine ⟨⟨hσ, hσ', hq, Nat.floor_le (by positivity), ?_⟩, Nat.floor_pos.mpr hq1⟩
  calc
    _ = D * (2 * 2 * (s : ℝ)^2 * q) := by norm_num
    _ ≤ D * (2 * s * (s : ℝ)^2 * q) := by gcongr
    _ = (2 * (s : ℝ)^3 * σ / 1) * (2 * D / σ^2 * (σ * q / 2)) := by field_simp
    _ ≤ _ := by gcongr

def interpolationLoss (s : ℕ) (a σ : ℝ) := 10 * (s : ℝ)^3 * σ / a

def layerLoss (s ν b : ℕ) (a σ : ℝ) :=
  interpolationLoss s a σ + (b : ℝ) / ν * (8 * (s : ℝ)^2 / a) ^ (s^3 : ℕ)

section Reduction

variable [Fact p.Prime] [NeZero t]
local notation "W₀" => W p t (ZMod p)

theorem packet_rank (fit : Fits s a σ q D m ν) (P : Packet (Reduct s t p) p)
    (supp : Supports S P a q) (large : m ≤ p)
    {g : G s (Polynomial W₀)} (hg : Horizontal S g D) (x : W₀) :
    Leaks P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : W₀)) g)
      (fun j => Unitriangular.map (evalRingHom (x + j.1.val)) g)
      (matrix (W.base x)) (interpolationLoss s a σ) := by
  obtain ⟨plus, sub, size, lift⟩ := supp.curve σ fit.pos fit.small fit.large
  choose w hw hw0 hws using lift g D hg 0
  let node (z : ℤ) := Unitriangular.map (evalRingHom (z : W₀)) g
  let line : Line (ZMod p) P.V P.B ν (D * (4 * s^2 * q)) (4 * (s : ℝ)^3 * σ / a) :=
    { F := P.F ∘ node
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := plus ∘ node
      sub := fun _ => sub _
      size := fun _ => size _
      w := w
      degree := hw
      constantCoeff := fun b v => by
        rw [coeff_zero_eq_eval_zero]
        simpa only [Function.comp_apply, node, Int.cast_zero, map_zero] using hw0 b v
      samples := fun b z h lh => by
        simpa only [Function.comp_apply, node, map_intCast] using hws b (z : W₀) h
          ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.orders) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) :=
    fun i j e => Fin.ext (CharP.natCast_injOn_Iio _ p
      (i.isLt.trans_le large) (j.isLt.trans_le large) e)
  obtain ⟨n, hn⟩ := cast_surjective p t x
  change (n : W₀) = x at hn
  subst x
  rw [map_intCast]
  suffices bound : Leaks P (fun j : Slot m ν => node j.1.val)
      (fun j => node (n + j.1.val)) (matrix (n : ZMod p)) (interpolationLoss s a σ) by
    simpa only [node, Int.cast_natCast, Int.cast_add] using bound
  apply (line.rank_bound m n hinj).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot], interpolationLoss]
  push_cast
  exact (add_le_add_right fit.degree _).trans (le_of_eq (by ring))

end Reduction

variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R] [NeZero t]
    [NeZero M] [Nontrivial (ZMod M)] {H : ℝ}

/-- Corrected Hermite transport at integral shift x. Its determinant is
nonzero by reduction modulo M, and the estimate holds after every left shift. -/
theorem corrected_good (fit : Fits s a σ q D m ν) (hν : 0 < ν)
    (P : Families s t) (str : P.Strong S a q)
    {g : G s (Polynomial R)} (hg : Horizontal S g D)
    (φ : 𝓞 K →+* ZMod M) {x : 𝓞 K} (hφ : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det)
    (hH : 0 ≤ H) (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp H) :
    Good K P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
      (fun j => Unitriangular.map (evalRingHom (algebraMap (𝓞 K) R x + j.1.val)) g)
      (corrected m ν b φ x) (layerCost m ν M H) (layerLoss s ν b a σ) := by
  refine Good.mk' (corrected_det φ hφ hunit) (corrected_cost φ x hH hx) ?_
  filter_upwards [eventually_ge_atTop m] with p hp _ ρ k
  refine leaks_corrected φ (residue K ρ) hunit ?_ ?_ ?_ hν (str p).dim
  · intro i j e
    simp only [e]
  · intro i j e
    simp only [e]
  · simpa only [← eval_map_curve, map_natCast, _root_.map_add, _root_.map_mul,
      eval_C_matrix, residue, RingHom.comp_apply] using packet_rank fit _ (str p) hp
        ((hg.map ρ).left k) (ρ (algebraMap (𝓞 K) R x))

end Consecutive.Gamma.Correction
