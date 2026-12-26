module

public import Runs.ElimDirection

/-!
# Counting translated prime factors
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial UniqueFactorizationMonoid

variable {F : Type*} [Field F] {P B : MvPolynomial Bool F}

/-- A translate of a prime polynomial is prime. -/
lemma prime_move (u v : F) (hp : Prime P) : Prime (move u v P) := by
  refine ⟨(move_eq_zero _ _ _).not.mpr hp.ne_zero, ?_, ?_⟩
  · intro h
    apply hp.not_isUnit
    simpa using IsUnit.map (move (-u) (-v)) h
  · intro A D h
    have e := map_dvd (move (-u) (-v)) h
    rw [move_move_neg,map_mul] at e
    rcases hp.dvd_or_dvd e with ha|hd
    · left
      simpa [move_move] using map_dvd (move u v) ha
    · right
      simpa [move_move] using map_dvd (move u v) hd

/-- Count only prime factors that genuinely involve both variables. -/
noncomputable def mixed (P : MvPolynomial Bool F) : Prop :=
  0 < degreeOf false P ∧ 0 < degreeOf true P

lemma mixed_degree (P : MvPolynomial Bool F) (h : mixed P) (i : Bool) :
    1 ≤ degreeOf i P := by cases i; exact h.1; exact h.2

open scoped Classical in
lemma mixed_filter (s : Multiset (MvPolynomial Bool F)) (hs : ∀ p ∈ s, Prime p) (i : Bool) :
    (s.filter mixed).card ≤ degreeOf i s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := hs p (by simp)
    have ht : ∀ q ∈ s, Prime q := fun q hq => hs q (by simp [hq])
    specialize ih ht
    rw [Multiset.prod_cons,degreeOf_mul_eq hp.ne_zero (bideg_prod_ge _ ht).1]
    by_cases hm : mixed p
    · rw [Multiset.filter_cons_of_pos s hm,Multiset.card_cons]
      have hb := mixed_degree p hm i
      omega
    · rw [Multiset.filter_cons_of_neg s hm]
      omega

/-- A mixed factor dividing a rectangle of translates gives a coloring
by at most A·min(k,l) labels. Equal labels give honest periods. -/
theorem orbit_labels {A k l : ℕ} (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k)
    (hY : B.degreeOf true ≤ A*l) (hp : Prime P) (hm : mixed P)
    (hd : ∀ i : Fin k, ∀ j : Fin l, move (i.val:F) (j.val:F) P ∣ B) :
    ∃ f : Fin k → Fin l → Fin (A*min k l), ∀ i j s t, f i j = f s t →
      move ((s.val:F)-i.val) ((t.val:F)-j.val) P = P := by
  classical
  let S := ((factors B).filter mixed).toFinset
  have hS (i : Bool) : S.card ≤ degreeOf i B :=
    (Multiset.toFinset_card_le _).trans
      ((mixed_filter (factors B) prime_of_factor i).trans
        (degree_le_of_dvd i (factors_prod hB).dvd hB))
  have hs : Fintype.card S ≤ A * min k l := by
    rw [Fintype.card_coe,← Nat.mul_min_mul_left]
    exact le_min ((hS false).trans hX) ((hS true).trans hY)
  have sel (i : Fin k) (j : Fin l) :
      ∃ p : S, Associated (move (i.val:F) (j.val:F) P) p.val := by
    obtain ⟨p,hp',a⟩ := factor_associated hB (prime_move _ _ hp) (hd i j)
    have hne := (prime_of_factor p hp').ne_zero
    have hm' (b : Bool) : 1 ≤ degreeOf b p := by
      apply le_trans _ (degree_le_of_dvd b a.dvd hne)
      rw [move_degree]
      exact mixed_degree P hm b
    exact ⟨⟨p,Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨hp',hm' false,hm' true⟩)⟩,a⟩
  choose g hg using sel
  refine ⟨fun i j => Fin.castLE hs ((Fintype.equivFin S) (g i j)),?_⟩
  intro i j s t he
  have eq := (Fintype.equivFin S).injective (Fin.castLE_injective hs he)
  apply associated_move_sub
  exact (hg i j).trans (by rw [eq]; exact (hg s t).symm)

end Consecutive.Elim
