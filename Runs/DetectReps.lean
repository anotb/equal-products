module

public import OAI.NumberTheory.ABC.Witt.JetBasic

/-!
# Nonvanishing representatives on a whole grid

The first branch chooses one linear combination of derivatives avoiding
all target hyperplanes. In the second every derivative in the product
identity vanishes at every target. A split of the multipliers modulo t
then produces the two representatives. The clearing factor J can be
taken to be one in the unnormalized argument.
-/

@[expose] public section

namespace Consecutive.Detect

open Finset MvPolynomial OAI.NumberTheory.ABC.Witt

variable {α ι κ σ K : Type*} [Field K] [Fintype ι]

/-- Avoid all the target hyperplanes at once. -/
theorem avoid [Fintype K] (s : Finset α) (v : α → ι → K)
    (hcard : #s < Fintype.card K) (h : ∀ a ∈ s, ∃ i, v a i ≠ 0) :
    ∃ c : ι → K, ∀ a ∈ s, ∑ i, c i * v a i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc⟩ := ih (lt_of_le_of_lt (card_le_card (subset_insert ..)) hcard)
      (fun b hb => h b (mem_insert_of_mem hb))
    obtain ⟨j,hj⟩ := h a (mem_insert_self ..)
    let bad (b : α) := -(∑ i, c i * v b i) / v b j
    have hlt : #((insert a s).image bad) < #(univ : Finset K) := by
      rw [card_univ]
      exact card_image_le.trans_lt hcard
    obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun i => c i + if j = i then t else 0, ?_⟩
    intro b hb
    simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    by_cases hbj : v b j = 0
    · have hba : b ≠ a := fun he => hj (he ▸ hbj)
      rw [hbj, mul_zero, add_zero]
      exact hc b ((mem_insert.mp hb).resolve_left hba)
    intro hz
    apply ht
    exact mem_image.mpr ⟨b,hb, ((eq_div_iff hbj).mpr (eq_neg_of_add_eq_zero_right hz)).symm⟩

variable {p s : ℕ} [Fact p.Prime]

noncomputable def lin (c : ι → K) (f : ι → WP σ s K) : WP σ s K :=
  ∑ i, C (c i) * f i

theorem lin_degree {c : ι → K} {f : ι → WP σ s K} {w : σ × Fin s → ℝ} {d : ℝ}
    (hf : ∀ i, Deg w d (f i)) : Deg w d (lin c f) :=
  Deg.sum fun i _ => (hf i).C_mul _

theorem lin_jet {f L : ι → WP σ s K} {z : σ → W p s K} {d J : WP σ s K}
    {ρ : ℝ} (h : ∀ i, Jet z ρ (J * f i) (d * L i)) (c : ι → K) :
    Jet z ρ (J * lin c f) (d * lin c L) := by
  rw [lin, lin, Finset.mul_sum, Finset.mul_sum]
  apply Jet.sum
  intro i _
  rw [mul_left_comm J, mul_left_comm d]
  exact (h i).mul_left _

omit [Fact p.Prime] in
theorem lin_nonvanishing [Fintype K] [Fintype α] (f : ι → WP σ s K)
    (T : α → σ → W p s K) (hcard : Fintype.card α < Fintype.card K)
    (h : ∀ a, ∃ i, waeval (T a) (f i) ≠ 0) :
    ∃ c : ι → K, ∀ a, waeval (T a) (lin c f) ≠ 0 := by
  obtain ⟨c,hc⟩ := avoid univ (fun a i => waeval (T a) (f i))
    (by simpa using hcard) (fun a _ => h a)
  refine ⟨c,fun a => ?_⟩
  simpa [lin, waeval_C] using hc a (mem_univ _)

variable [Fintype κ]

/-- The second branch is a consequence of the contact and split
congruences at a single center. -/
theorem vanish_jet {J d t V : WP σ s K} {f R L A H : κ → WP σ s K}
    {z : σ → W p s K} {ρ : ℝ}
    (heq : t + V = ∑ i, R i * f i)
    (hjet : ∀ i, Jet z ρ (J * f i) (d * L i))
    (hsplit : ∀ i, Jet z ρ (d * R i) (A i + t * H i)) :
    Jet z ρ (J * (d * V - ∑ i, A i * f i))
      (d * t * ((∑ i, H i * L i) - J)) := by
  have haux : Jet z ρ (J * d * (t + V))
      (J * (∑ i, A i * f i) + d * t * (∑ i, H i * L i)) := by
    rw [heq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply Jet.sum
    intro i _
    refine Jet.trans (g := J * (d * R i) * f i) ?_ ?_
    · exact Jet.of_eq (by ring)
    apply (((hsplit i).mul_left J).mul_right (f i)).trans
    refine Jet.trans (g := J * (A i * f i) + t * H i * (J * f i)) ?_ ?_
    · exact Jet.of_eq (by ring)
    apply ((Jet.refl (J * (A i * f i))).add ((hjet i).mul_left (t * H i))).trans
    exact Jet.of_eq (by ring)
  have h := haux.sub (Jet.refl (J * (d*t + ∑ i, A i * f i)))
  exact (Jet.of_eq (by ring)).trans (h.trans (Jet.of_eq (by ring)))

/-- The explicit pair is one of two forms. This preserves all the
degree and energy estimates for later substitutions. -/
def Form (J d t V : WP σ s K) (f L : ι → WP σ s K) (idx : κ → ι)
    (A H : κ → WP σ s K) (F G : WP σ s K) : Prop :=
  (∃ c : ι → K, F = J * (t * lin c f) ∧ G = d * t * lin c L) ∨
    (F = J * (d * V - ∑ i, A i * f (idx i)) ∧
     G = d * t * ((∑ i, H i * L (idx i)) - J))

/-- Joint extraction at the targets, with congruence required on a possibly
larger set of labels. The smaller family of shifts used in the product
identity is embedded in the available shifts by idx. -/
theorem representatives [Fintype α] [Fintype K]
    {J d t V : WP σ s K} {f L : ι → WP σ s K} {R A H : κ → WP σ s K}
    (idx : κ → ι) {Z : Set (σ → W p s K)} (T : α → σ → W p s K)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ a, T a ∈ Z)
    (hJ : ∀ a, waeval (T a) J ≠ 0) (hm : ∀ a, waeval (T a) (d*t) ≠ 0)
    (hcard : Fintype.card α < Fintype.card K)
    (hreach : ∀ a b i, waeval (T a) (f (idx i)) ≠ 0 → ∃ j, waeval (T b) (f j) ≠ 0)
    (heq : t + V = ∑ i, R i * f (idx i))
    (hjet : ∀ z ∈ Z, ∀ i, Jet z ρ (J * f i) (d * L i))
    (hsplit : ∀ z ∈ Z, ∀ i, Jet z ρ (d * R i) (A i + t * H i)) :
    ∃ F G : WP σ s K, (∀ z ∈ Z, Jet z ρ F G) ∧ d*t ∣ G ∧
      (∀ a, waeval (T a) F = waeval (T a) G ∧ waeval (T a) G ≠ 0) ∧
      Form J d t V f L idx A H F G := by
  by_cases hw : ∃ a i, waeval (T a) (f (idx i)) ≠ 0
  · obtain ⟨a,i,hi⟩ := hw
    obtain ⟨c,hc⟩ := lin_nonvanishing f T hcard (fun b => hreach a b i hi)
    let F := J * (t * lin c f)
    let G := d * t * lin c L
    have hj (z) (hz : z ∈ Z) : Jet z ρ F G := by
      change Jet z ρ (J * (t * lin c f)) (d * t * lin c L)
      rw [mul_left_comm J, mul_comm d t, mul_assoc]
      exact (lin_jet (hjet z hz) c).mul_left _
    refine ⟨F,G,hj,dvd_mul_right ..,?_,.inl ⟨c,rfl,rfl⟩⟩
    intro b
    have hv := (hj _ (hT b)).waeval hρ
    refine ⟨hv, ?_⟩
    have hm' := hm b
    rw [map_mul] at hm'
    rw [← hv, show F = _ from rfl, map_mul, map_mul]
    exact mul_ne_zero (hJ b) (mul_ne_zero (right_ne_zero_of_mul hm') (hc b))
  · push Not at hw
    let F := J * (d * V - ∑ i, A i * f (idx i))
    let G := d * t * ((∑ i, H i * L (idx i)) - J)
    have hj (z) (hz : z ∈ Z) : Jet z ρ F G :=
      vanish_jet (L := L ∘ idx) heq (fun i => hjet z hz (idx i)) (hsplit z hz)
    refine ⟨F,G,hj,dvd_mul_right ..,?_,.inr ⟨rfl,rfl⟩⟩
    intro b
    have hv := (hj _ (hT b)).waeval hρ
    refine ⟨hv, ?_⟩
    have hsum := congrArg (waeval (T b)) heq
    simp only [map_add, map_sum, map_mul, hw b, mul_zero, sum_const_zero] at hsum
    have hV := eq_neg_of_add_eq_zero_right hsum
    rw [← hv]
    dsimp only [F]
    simp only [map_mul, map_sub, map_sum, hw b, mul_zero, sum_const_zero, sub_zero, hV, mul_neg]
    exact neg_ne_zero.mpr (mul_ne_zero (hJ b) (by simpa only [map_mul] using hm b))

/-- Degree and energy use the same formula with different weights. -/
theorem Form.bounds {J d t V : WP σ s K} {f L : ι → WP σ s K} {idx : κ → ι}
    {A H : κ → WP σ s K} {F G : WP σ s K}
    (h : Form J d t V f L idx A H F G)
    {w : σ × Fin s → ℝ} {j D T v a b x y : ℝ}
    (hJ : Deg w j J) (hd : Deg w D d) (ht : Deg w T t) (hV : Deg w v V)
    (hf : ∀ i, Deg w x (f i)) (hL : ∀ i, Deg w y (L i))
    (hA : ∀ i, Deg w a (A i)) (hH : ∀ i, Deg w b (H i)) :
    Deg w (j + max (T+x) (max (D+v) (a+x))) F ∧
    Deg w (D+T + max y (max (b+y) j)) G := by
  rcases h with ⟨c,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hJ.mul ((ht.mul (lin_degree hf)).mono (le_max_left ..)),
      (hd.mul ht).mul ((lin_degree hL).mono (le_max_left ..))⟩
  · have ha := Deg.sum (s := univ) (fun i _ => (hA i).mul (hf (idx i)))
    have hb := Deg.sum (s := univ) (fun i _ => (hH i).mul (hL (idx i)))
    exact ⟨hJ.mul ((((hd.mul hV).mono (le_max_left ..)).sub
        (ha.mono (le_max_right ..))).mono (le_max_right ..)),
      (hd.mul ht).mul (((hb.mono (le_max_left ..)).sub
        (hJ.mono (le_max_right ..))).mono (le_max_right ..))⟩

end Consecutive.Detect
