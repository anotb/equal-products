module

public import Runs.RankCut

/-!
# The numerical saving in the collapsed placement

The harmless constants cover both a rectangle of labels with two
Taylor directions and the fixed-length argument with one direction.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (exp log)

variable {n : ℕ} {β lam κ B v Ns : ℝ}

def budget (n : ℕ) (β lam B Ns : ℝ) (D b : Type) : ℝ :=
  n * log (Nat.card D) + log Ns + n * log (Nat.card b) - β*lam/4*(n * B)

structure Scale (n : ℕ) (β lam κ B : ℝ) : Prop where
  hβ : 0 ≤ β
  hlam : 0 ≤ lam
  hκ : 0 ≤ κ
  hB : 0 ≤ B
  gap : 204 ≤ β*(κ-lam)
  patterns : n * log 3 + log 576 ≤ β*lam/4*(n*B)

variable {I D b V A C F T Z : Type} [Field F]

theorem Scale.afford (sc : Scale n β lam κ B) (hp : 0 ≤ 576*Ns)
    {k : ℝ} (h : k*v ≤ exp (102*(n*B)) * (576*Ns)) :
    k * exp (β*n/2 * (-κ * B)) * v ≤ exp (β*n/2 * (-lam * B)) * (576*Ns) := by
  have hn : 0 ≤ (n : ℝ) * B := mul_nonneg (by positivity) sc.hB
  have e : β*n/2 * (-κ * B) + 102*(n*B) ≤ β*n/2 * (-lam * B) := by
    linarith only [mul_le_mul_of_nonneg_right sc.gap hn]
  rw [mul_comm k, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr e) hp

theorem Scale.count (sc : Scale n β lam κ B) (D b : Type)
    [Fintype D] [Fintype b] [Nonempty D] [Nonempty b] (hp : 0 < Ns) :
    3^n * (exp (β*n/2 * (-lam * B)) * (card (D × b) : ℝ)^n * (576*Ns))
        ≤ exp (budget n β lam B Ns D b) := by
  have hD : 0 < (card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : 0 < (card b : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, ← Real.log_le_iff_le_exp (by positivity)]
  unfold budget
  simp (disch := positivity) only [Nat.card_eq_fintype_card, Real.log_mul,
    Real.log_pow, Real.log_exp]
  linarith only [sc.patterns]

variable [Fintype I] [Fintype D] [Fintype b] [Fintype V] [Fintype T] [Fintype Z]

structure TagBound (W : I → Matrix T Z F) (n : ℕ) (B Ns : ℝ) : Prop where
  pos : 0 < Ns
  shared : LowRank (576*Ns) (vcat W)
  individual : ∃ v : ℝ, 0 ≤ v ∧ card I * v ≤ exp (102*(n*B)) * (576*Ns) ∧
    ∀ i, LowRank v (W i)

theorem saved_cut [Nonempty D] [Nonempty b] {m : D → A} {l : D → C}
    {R : I → Fin n → Matrix D D F} {f : A → Matrix V b F}
    {g : I → Fin n → C → Matrix V b F} {W : I → Matrix T Z F}
    (sc : Scale n β lam κ B) (hb : TagBound W n B Ns)
    (hs : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
    LowRank (exp (budget n β lam B Ns D b)) (cut β m l R f g W) := by
  obtain ⟨v,hv,hc,hW⟩ := hb.individual
  have hp : 0 ≤ 576*Ns := hb.shared.nonneg
  refine (rank_cut hs ?_ ?_ hp hv (sc.afford hp hc) ?_ hb.shared hW).mono
    (sc.count D b hb.pos)
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sc.hlam) sc.hB
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sc.hκ) sc.hB
  · linarith

end Consecutive.Rank
