module

public import Runs.WittLocal

/-!
# Uniform Witt-grid bounds

The constants here are independent of p and of the growing side lengths.
The statement allows arbitrary Witt translates. For integer marks, take
the negatives of their images as translates.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {p m b C : ℕ} {ι K : Type} [Field K] [Fact p.Prime]

structure Witness (b C : ℕ) (dx dy : ℝ) (z : ι → Bool → W p (m+1) K)
    (f : WP Bool (m+1) K) : Prop where
  ne : f ≠ 0
  degX : Deg (row p false) (dx * (p:ℝ)^m) f
  degY : Deg (row p true) (dy * (p:ℝ)^m) f
  en : Deg (energy p) (C * (p:ℝ)^m) f
  localOrder : ∀ i, Local p b (z i) f

theorem Witness.weaken {dx dy dx' dy' : ℝ} {z : ι → Bool → W p (m+1) K}
    {f : WP Bool (m+1) K} (hf : Witness b C dx dy z f)
    (hx : dx ≤ dx') (hy : dy ≤ dy') :
    Witness b C dx' dy' z f :=
  ⟨hf.ne, hf.degX.mono (mul_le_mul_of_nonneg_right hx (by positivity)),
    hf.degY.mono (mul_le_mul_of_nonneg_right hy (by positivity)), hf.en, hf.localOrder⟩

/-- u and v may grow arbitrarily, with m, n and C fixed. -/
theorem scales_large (Q : ℕ) :
    ∃ m n C : ℕ, 10^6 ≤ m ∧ 0 < n ∧ 0 < C ∧
      (m+1+2) * (4*(m+1)+1) < n ∧
      ∀ {u v b : ℕ}, 0 < u → 0 < v → b ≤ 90*n →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι * (2 * 400^2) ≤ Q * (u*v) →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C ((u+101)*n) ((v+101)*n) z f := by
  obtain ⟨m, hm⟩ : ∃ m, m = slots 2 100 Q := ⟨_, rfl⟩
  have hmpos : 0 < m := (show 0 < 10^6 by norm_num).trans_le (hm ▸ slots_ge _ _ _)
  obtain ⟨n, hn⟩ : ∃ n, n = m^3 + (m+1+2) * (4*(m+1)+1) + 1 := ⟨_,rfl⟩
  have hnpos : 0 < n := by omega
  have hnloss : (m+1+2) * (4*(m+1)+1) < n := by omega
  refine ⟨m,n,202*m*n,(hm ▸ slots_ge _ _ _),hnpos,Nat.mul_pos (Nat.mul_pos (by decide) hmpos) hnpos,hnloss,?_⟩
  intro u v b hu hv hb ι _ hcard p _ K _ _ z
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨f,hf,hx,hy,he,hg⟩ := simultaneous hm hu hv
    (Nat.mul_pos hnpos (pow_pos hp m)) (Nat.mul_le_mul_right _ (by omega)) hcard z
  refine ⟨f,hf,?_,?_,?_,fun i => local_of_order (hg i) ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hx
  · simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hy
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using he
  · have hbound : b + (m+1+2)*(4*(m+1)+1) + 1 ≤ 97*n := by omega
    have hR : (b : ℝ) + (↑(m+1 : ℕ)+2)*(4*↑(m+1 : ℕ)+1)+1 ≤ 97*n := by
      exact_mod_cast hbound
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR (pow_nonneg (Nat.cast_nonneg _) _)

/-- The cutoff for one fixed length. For the marks in the paper the
index count is at most 21 k l. This argument needs only that count. -/
theorem fixed_grid_large (l : ℕ) :
    ∃ m A b C : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k : ℕ}, 51 ≤ k → ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 21*k*l →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C (0.03*k*A) (1.20*A) z f := by
  obtain ⟨m,n,C,hm,hn,hC,hloss,h⟩ := scales_large (21*l*(2*400^2))
  refine ⟨m,100*n,90*n,C,hm,by omega,by ring,hC,by omega,?_⟩
  intro k hk ι _ hcard p _ K _ _ z
  have hd : Fintype.card ι * (2 * 400^2) ≤ 21*l*(2*400^2) * (k*10) := by
    calc
      _ ≤ (21*k*l) * (2 * 400^2) := Nat.mul_le_mul_right _ hcard
      _ = 21*l*(2*400^2) * (k*1) := by ring
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨f,hf⟩ := h (by omega : 0 < k) (by decide : 0 < 10) le_rfl hd z
  refine ⟨f,hf.weaken ?_ ?_⟩
  · have hk' : (51 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) n]
  · push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) n]

private theorem coarse_side {δ : ℝ} {q k : ℕ} (hq : 0 < q)
    (hδq : 1 ≤ δ * q) (hk : 102*q ≤ k) :
    (↑(k/q+1 : ℕ) + 101 : ℝ) ≤ 100 * δ * k := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd : (↑(k/q : ℕ) : ℝ) * q ≤ k := by exact_mod_cast Nat.div_mul_le_self k q
  have hk' : (102 : ℝ) * q ≤ k := by exact_mod_cast hk
  apply le_of_mul_le_mul_right _ hq'
  push_cast
  linarith only [hd, hk', Nat.cast_nonneg (α:=ℝ) k,
    mul_le_mul_of_nonneg_right hδq (Nat.cast_nonneg (α:=ℝ) k)]

/-- The side lengths may grow at unrelated rates. The number of slots m
depends only on C₀ and δ, even when one length is much larger. -/
theorem growing_grid_large (C₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m A b C k₀ : ℕ, 10^6 ≤ m ∧ 100 ≤ A ∧ 2*b = A ∧ 0 < C ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ (C₀*k)*(C₀*l) →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C (δ*k*A) (δ*l*A) z f := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/δ)
  have hq0 : 0 < q := Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : 0 < (1:ℝ)/δ).trans hq)
  have hδq : 1 ≤ δ * q := (div_lt_iff₀ hδ).mp hq |>.le.trans_eq (mul_comm ..)
  obtain ⟨m,n,C,hm,hn,hC,hloss,h⟩ := scales_large (C₀^2 * q^2 * (2*400^2))
  refine ⟨m,100*n,50*n,C,102*q,hm,by omega,by ring,hC,by omega,?_⟩
  intro k l hk hl ι _ hcard p _ K _ _ z
  have hd : Fintype.card ι * (2 * 400^2) ≤
      C₀^2 * q^2 * (2*400^2) * ((k/q+1)*(l/q+1)) := by
    calc
      _ ≤ ((C₀*k)*(C₀*l)) * (2 * 400^2) := Nat.mul_le_mul_right _ hcard
      _ ≤ ((C₀*((k/q+1)*q))*(C₀*((l/q+1)*q))) * (2 * 400^2) := by
        gcongr <;> rw [add_mul,one_mul] <;> exact (Nat.lt_div_mul_add hq0).le
      _ = _ := by ring
  obtain ⟨f,hf⟩ := h (Nat.succ_pos _) (Nat.succ_pos _) (by omega : 50*n ≤ 90*n) hd z
  refine ⟨f,hf.weaken ?_ ?_⟩
  · apply (mul_le_mul_of_nonneg_right (coarse_side hq0 hδq hk) (Nat.cast_nonneg n)).trans_eq
    push_cast
    ring
  · apply (mul_le_mul_of_nonneg_right (coarse_side hq0 hδq hl) (Nat.cast_nonneg n)).trans_eq
    push_cast
    ring

theorem scales (Q : ℕ) :
    ∃ m n C : ℕ, 0 < m ∧ 0 < n ∧ 0 < C ∧
      (m+1+2) * (4*(m+1)+1) < n ∧
      ∀ {u v b : ℕ}, 0 < u → 0 < v → b ≤ 90*n →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι * (2 * 400^2) ≤ Q * (u*v) →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C ((u+101)*n) ((v+101)*n) z f := by
  obtain ⟨m,n,C,hm,h⟩ := scales_large Q
  exact ⟨m,n,C,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

theorem fixed_grid (l : ℕ) :
    ∃ m A b C : ℕ, 0 < m ∧ 100 ≤ A ∧ 10*b = 9*A ∧ 0 < C ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k : ℕ}, 51 ≤ k → ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 21*k*l →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C (0.03*k*A) (1.20*A) z f := by
  obtain ⟨m,A,b,C,hm,h⟩ := fixed_grid_large l
  exact ⟨m,A,b,C,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

theorem growing_grid (C₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m A b C k₀ : ℕ, 0 < m ∧ 100 ≤ A ∧ 2*b = A ∧ 0 < C ∧
      100*((m+1+2)*(4*(m+1)+1)) < A ∧
      ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ (C₀*k)*(C₀*l) →
      ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
        (z : ι → Bool → W p (m+1) K), ∃ f,
          Witness b C (δ*k*A) (δ*l*A) z f := by
  obtain ⟨m,A,b,C,k₀,hm,h⟩ := growing_grid_large C₀ hδ
  exact ⟨m,A,b,C,k₀,(show 0 < 10^6 by norm_num).trans_le hm,h⟩

end Consecutive.WittGrid
