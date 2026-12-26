module

public import Runs.RankFibreForms
public import Runs.PriceAdmits

/-! The two scaled matrices have entries in the ring of integers, even
at algebraic helper points. Only the displayed coordinate of the label
needs a binomial property. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank.FibrePair

open Consecutive.Label Consecutive.Fibre Consecutive.Price.Readout
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {σ K Λ : Type} [Field K] [CharZero K] {q : σ} {B N T L J : ℕ}
    {z : σ → K} {x : Λ → σ → K}

/-- At a rational target the binomial condition follows by integer-valuedness. -/
theorem integer_label (q : σ) (B N : ℕ) (x : σ → ℤ) :
    JetLabel (coefficient (K := K)) q B N (fun i => (x i : K)) := by
  obtain ⟨h₁,h₂⟩ := integer_jetLabel K q B N x
  have hu : (Int.castRingHom K).range ≤ (coefficient (K := K)).range := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(i : 𝓞 K),by simp⟩
  exact ⟨fun i => hu (h₁ i), fun i hi v => hu (h₂ i hi v)⟩

theorem helper_label {d : ℕ} {b : ℤ}
    (x : σ → 𝓞 K) (α : 𝓞 K) (hd : 0 < d)
    (hroot : (ascPochhammer K d).eval ((α:K) + 1) = (d.factorial:K) * (b:K))
    (v : ℤ) (hq : (x q : K) = (α:K) + v) (N : ℕ) :
    JetLabel coefficient q (clearing d N) N (coefficient ∘ x) := by
  have hsub : Algebra.adjoin ℤ ({(α:K)} : Set K) ≤ integralClosure ℤ K :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr α.property)
  refine ⟨fun i => ⟨x i,rfl⟩, ?_⟩
  intro m hm u
  have he : (coefficient ∘ x) q = (α:K) + v := hq
  rw [he,add_assoc,← Int.cast_add]
  have ht := clearing_mul_multichoose_mem_adjoin hd hroot hm (v+u)
  exact ⟨⟨_,hsub ht⟩,rfl⟩

theorem diff_le {o m : Mon σ J} (hle : m.val ≤ o.val) :
    (o.val-m.val).degree ≤ J-m.val.degree := by
  have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add] at h
  have ho := o.le
  omega

theorem integral_piece {z : Λ → σ → K} (i : Λ)
    (h : JetLabel coefficient q B N (z i))
    (hT : 0 < T) (hL : L ≤ N*T)
    (p : Mon σ J × Mon σ J) (v : Fin L × Fin L) :
    ∃ a : 𝓞 K, coefficient a = pieces q B N T J L z i p v := by
  classical
  rw [pieces,rowScale,Matrix.of_apply,tags,Matrix.of_apply]
  split
  next he =>
    rw [weight, map_mul]
    exact integralJets_coeff
      (Subring.mul_mem _ (h.tag_mem hT (v.1.isLt.trans_le hL))
        (h.tag_mem hT (v.2.isLt.trans_le hL))) (diff_le he)
  next => exact ⟨0, by simp⟩

theorem integral_row (h : JetLabel coefficient q B N z)
    (hT : 0 < T) {I : Bool → Finset (σ →₀ ℕ)}
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T) {M : MvPolynomial σ K}
    (hM : translate z M ∈ integralJets σ coefficient N.lcmUpto)
    (t : Bool) (r : Decode.Row I) (o : Mon σ J) :
    ∃ a : 𝓞 K, coefficient a = rows q B N T J I M z t r o := by
  rw [rows, Matrix.of_apply]
  split
  · have hp : translate z (basisMonomial K q B T r.2.val) ∈ integralJets σ coefficient N.lcmUpto := by
      have hf := h.freeProduct_mem hT (hi _ _ r.2.property)
        (Nat.zero_lt_of_lt (hi _ _ r.2.property)) (Nat.zero_lt_of_lt (hi _ _ r.2.property))
      rw [freeProduct_zero] at hf
      exact hf
    rw [map_mul,map_pow]
    exact integralJets_coeff (Subring.mul_mem _ (Subring.pow_mem _ hM _) hp) le_rfl
  · exact ⟨0,map_zero _⟩

end Consecutive.Rank.FibrePair
