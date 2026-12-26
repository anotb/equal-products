module

public import Runs.FinalShift

/-! # The high-pair estimate reduces to the noncancelling case -/

@[expose] public section
noncomputable section

namespace Consecutive.Final

open Ratio Real Filter Shift

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {γ : ℝ} {A B : ℕ}

/-- A new pair shares all but a factorial loss of the original gcd.
Its second starting point is negligible relative to its first. -/
theorem transform (H : PairShape x k y l M) (D : LogDirections x k y l M)
    (hA : 0 < A) (hB : 0 < B) (h : Narrow A B x y)
    (hγ : 0 < γ) (hb : BigGCD x k y l M γ) :
    let z := fun n => start A B (x n) (k n) (y n) (l n)
    let t := fun n => size A B (k n) (l n)
    PairShape x k z t M ∧ NoCancellation x z ∧ BigGCD x k z t M (γ/2) := by
  intro z t
  let K := fun n => max (k n) (l n)
  let E := fun n => apart (A*x n) (B*y n)
  obtain ⟨c,hc,hc'⟩ := big_direction H D hA hB
  have hlarge : ∀ᶠ n in atTop, 1 < E n := by
    filter_upwards [hc',H.max_tendsto.eventually (eventually_ge_atTop 1)] with n hn hk
    exact (hk.trans (size_ge hA B (k n) (l n))).trans_lt hn.1
  have hsmall (U : ℝ) (hU : 0 < U) :
      ∀ᶠ n in atTop, U*(z n:ℝ) ≤ min (x n : ℝ) (y n : ℝ) := by
    filter_upwards [h.to_apart hlarge U hU] with n hn
    have hsub : z n ≤ E n := Nat.sub_le _ _
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub) hU.le).trans hn
  have hclean : NoCancellation x z := clean_of_small fun U hU =>
    (hsmall U hU).mono fun n hn => hn.trans (min_le_left _ _)
  have hbad : BigGCD x k z t M (γ/2) := by
    filter_upwards [H.small (γ/4) (by positivity), hb, hc',
      H.fst.eventually (eventually_gt_atTop 0), H.snd.eventually (eventually_gt_atTop 0)]
      with n hs h₀ hn hk hl
    have hT := hn.1
    unfold size width at hT
    have hv := log_gcd_translated hA hB hk hl (lt_of_le_of_lt
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hT)
    unfold z t start size width
    linarith only [hv,h₀,hs]
  have hzt : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => size_ge hA B (k n) (l n)) H.max_tendsto
  refine ⟨⟨H.fst,hzt,?_,?_,small_size H hA B⟩,hclean,hbad⟩
  · filter_upwards [H.pos,hc'] with n hp hn
    have hT := hn.1
    unfold size at hT
    exact ⟨hp.1,Nat.sub_pos_of_lt ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans_lt hT)⟩
  · obtain ⟨U,hU,hU'⟩ := H.size
    let s := 2*((A : ℝ)+B)
    let U' := max U (max (s*U) c⁻¹)
    have hu : U ≤ U' := le_max_left _ _
    have hs : s*U ≤ U' := le_max_of_le_right (le_max_left _ _)
    have hi : c⁻¹ ≤ U' := le_max_of_le_right (le_max_right _ _)
    refine ⟨U',hU.trans hu,?_⟩
    filter_upwards [hU',hc',hsmall 1 zero_lt_one,H.mass_pos] with n hn ht he hm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
    rw [one_mul] at he
    obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
    have hx' : z n ≤ x n := Nat.cast_le.mp he₁
    have hy' : z n ≤ y n := Nat.cast_le.mp he₂
    have h₅ : (K n : ℝ)*log (z n) ≤ U*M n := by
      unfold K
      rcases le_total (l n) (k n) with hkl | hkl
      · rw [max_eq_left hkl]
        exact (mul_le_mul_of_nonneg_left (log_mono_nat hx') (Nat.cast_nonneg _)).trans h₂
      · rw [max_eq_right hkl]
        exact (mul_le_mul_of_nonneg_left (log_mono_nat hy') (Nat.cast_nonneg _)).trans h₄
    have h₆ : (t n : ℝ) = s * (K n : ℝ) := by
      simp only [t,s,size,width,K,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,mul_assoc]
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hu
      (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _))),
      h₂.trans (mul_le_mul_of_nonneg_right hu hm.le),?_,?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hi
        (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _)))
      rw [le_inv_mul_iff₀ hc]
      exact ht.2
    · rw [h₆, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h₅ (by unfold s; positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs hm.le)

theorem CleanPair.pairEstimate (h : CleanPair) : PairEstimate := by
  intro x k y l M hk hl hp size small direc γ hγ
  have H : PairShape x k y l M := ⟨hk,hl,hp,size,small⟩
  have D : LogDirections x k y l M := direc
  by_contra fail
  have hsub := frequently_atTop.mp (not_eventually.mp fail)
  choose u hu hb using hsub
  have tu : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have H' := H.comp tu
  have D' := D.comp tu
  have hb' : BigGCD (x ∘ u) (k ∘ u) (y ∘ u) (l ∘ u) (M ∘ u) γ :=
    Eventually.of_forall fun n => le_of_not_gt (hb n)
  by_cases hclean : NoCancellation (x ∘ u) (y ∘ u)
  · exact h _ _ _ _ _ H' hclean γ hγ hb'
  obtain ⟨A,B,hA,hB,v,tv,hv⟩ := extract_narrow hclean
  obtain ⟨Ht,hc,hb''⟩ := transform (H'.comp tv) (D'.comp tv) hA hB hv hγ (hb'.comp tv)
  exact h _ _ _ _ _ Ht hc _ (half_pos hγ) hb''

end Consecutive.Final
