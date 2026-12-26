module

public import Runs.RankReadout
public import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# From integral tags to every residue field

The tag matrices are evaluated and cleared over a number field before
choosing the certificate prime. Every nonzero minor in the residue field
has a nonzero lift. Hence the rank estimates persist without any good
reduction assumption on the change of basis.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Price.Readout Consecutive.IntegerProxy
open NumberField
open Real (exp)

variable {R K F I T U : Type} [CommRing R] [Field K] [Field F]
    [Fintype I] [Fintype T] [Fintype U] {n : ℕ} {B Ns : ℝ}

theorem rank_under_map (M : Matrix T U R) {f : R →+* K}
    (hf : Function.Injective f) (φ : R →+* F) :
    (M.map φ).rank ≤ (M.map f).rank := by
  obtain ⟨a,b,h⟩ := ((M.map φ).le_rank_iff_minor _).mp le_rfl
  refine ((M.map f).le_rank_iff_minor _).mpr ⟨a,b,?_⟩
  have g : φ (M.submatrix a b).det ≠ 0 := by
    rw [φ.map_det]
    exact h
  have t : f (M.submatrix a b).det ≠ 0 := by
    rw [← map_zero f, hf.ne_iff]
    exact fun h => g (h ▸ map_zero φ)
  rw [f.map_det] at t
  exact t

theorem lowRank_under_map {M : Matrix T U R} {f : R →+* K}
    (hf : Function.Injective f) (φ : R →+* F)
    {r : ℝ} (h : LowRank r (M.map f)) : LowRank r (M.map φ) :=
  le_trans (Nat.cast_le.mpr (rank_under_map M hf φ)) h

theorem TagBound.reduce {M : I → Matrix T U R} {f : R →+* K}
    (h : TagBound (fun i => (M i).map f) n B Ns)
    (hf : Function.Injective f) (φ : R →+* F) :
    TagBound (fun i => (M i).map φ) n B Ns := by
  obtain ⟨hp,hs,v,hv,hc,hi⟩ := h
  exact ⟨hp,lowRank_under_map (M := vcat M) hf φ hs,
    v,hv,hc,fun i => lowRank_under_map hf φ (hi i)⟩

omit [Fintype T] in
theorem TagBound.smul {W : I → Matrix T U K} (h : TagBound W n B Ns)
    (a : K) : TagBound (a • W) n B Ns := by
  obtain ⟨hp,hs,v,hv,hc,hi⟩ := h
  exact ⟨hp,hs.smul _,v,hv,hc,fun i => (hi i).smul _⟩

def rowScale (a : T → K) (W : Matrix T U K) : Matrix T U K :=
  Matrix.of fun t u => a t * W t u

theorem TagBound.rows {W : I → Matrix T U K} (h : TagBound W n B Ns) (a : T → K) :
    TagBound (fun i => rowScale a (W i)) n B Ns := by
  classical
  obtain ⟨hp,hs,v,hv,hc,hi⟩ := h
  refine ⟨hp,?_,v,hv,hc,fun i => ?_⟩
  · have e : vcat (fun i => rowScale a (W i)) =
        Matrix.diagonal (fun t : I × T => a t.2) * vcat W := by
      ext t u
      simp [rowScale,vcat]
    rw [e]
    exact hs.mul_left _
  · have e : rowScale a (W i) = Matrix.diagonal a * W i := by
      ext
      simp [rowScale]
    rw [e]
    exact (hi i).mul_left _

variable {P : ProbeParameters} {σ : Type} [Finite σ] [Fintype P.Target] {J a b d : ℕ}
    {M : Tags P (Mon σ J) U (𝓞 K)} {W : Tags P (Mon σ J) U K}

structure IntegralDims (P : ProbeParameters) [Fintype P.Target] (σ : Type)
    (M : Tags P (Mon σ J) U (𝓞 K)) (a b d : ℕ) (Ns : ℝ) where
  W : Tags P (Mon σ J) U K
  c : Mon σ J × Mon σ J → K
  data : ReadoutDims P σ W a b d Ns
  lifts : tagsMap M (algebraMap _ K) = fun i t => rowScale c (W i t)

theorem IntegralDims.target (D : IntegralDims P σ M a b d Ns)
    (φ : 𝓞 K →+* F) :
    TagBound (tagsMap M φ P.star) P.σ.n P.σ.B Ns := by
  have h : TagBound (tagsMap M (algebraMap _ K) P.star) P.σ.n P.σ.B Ns := by
    rw [D.lifts]
    exact D.data.target.rows D.c
  exact TagBound.reduce (M := M P.star) h (fun _ _ e => Subtype.ext e) φ

theorem IntegralDims.helpers (D : IntegralDims P σ M a b d Ns)
    (φ : 𝓞 K →+* F) (A : Finset (Helpers P)) (hA : (A.card : ℝ) ≤ exp (101*P.X)) :
    TagBound (chosen A (fun i : Helpers P => tagsMap M φ i.val)) P.σ.n P.σ.B Ns := by
  have h : TagBound (chosen A (fun i : Helpers P => tagsMap M (algebraMap _ K) i.val))
      P.σ.n P.σ.B Ns := by
    rw [D.lifts]
    exact (D.data.helpers A hA).rows D.c
  exact TagBound.reduce (M := chosen A (fun i : Helpers P => M i.val))
    h (fun _ _ e => Subtype.ext e) φ

end Consecutive.Rank
