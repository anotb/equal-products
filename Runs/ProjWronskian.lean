module

public import Runs.ProjCalculus
public import OAI.NumberTheory.ABC.Zero.Eliminate
import OAI.NumberTheory.ABC.Zero.Wronskian

/-!
# Elimination with coefficients

Adapted from OpenAI's OAI.NumberTheory.ABC.Zero.Eliminate (Apache 2.0,
revision 25d68c071b48). This version retains the derivative representation
through each determinant expansion. Its order bound uses energy rather
than total degree, so increasing the lengths does not increase the sizes
of the determinants. We also omit the powering step.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid.Projection
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero
open Finsupp (weight)

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
  {f g : WP σ s K} {L : σ → ℕ} {d r : ℝ} {a : ℕ} {k l : Fin s}

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

private theorem preserve (i : σ) (u : Fin s) {j : σ} {v : Fin s}
    (h : D p j v g = 0) (n : ℕ) : D p j v ((D p i u)^[n] g) = 0 := by
  rw [(commute_D p j i v u).iterate_right n g, h]
  exact Function.iterate_fixed (map_zero _) _

private theorem lastD (i : σ) (u : Fin s) (hg : g ≠ 0) {b : ℕ}
    (h : (D p i u)^[b] g = 0) :
    ∃ n < b, (D p i u)^[n] g ≠ 0 ∧ ∀ m > n, (D p i u)^[m] g = 0 := by
  induction b with
  | zero => exact (hg h).elim
  | succ b ih =>
    by_cases hz : (D p i u)^[b] g = 0
    · obtain ⟨n, hn, he⟩ := ih hz
      exact ⟨n, by omega, he⟩
    refine ⟨b, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, h]
    exact Function.iterate_fixed (map_zero _) _

theorem energy_iterate (i : σ) (u : Fin s) (hg : Deg (energy p) d g) (n : ℕ) :
    Deg (energy p) (d - n * (u.val * P[u])) ((D p i u)^[n] g) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add_one, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, energy, wt] using
      ih.energy_invDeriv (Finsupp.single (i, u) 1)

/-- At a positive level, the nilpotence bound is independent of L. -/
theorem vanishD (i : σ) (hk : 1 ≤ k.val) (hg : Deg (energy p) (a * P[k]) g) :
    (D p i k)^[a + 1] g = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (energy_nonneg p)).high ?_) (energy_iterate i k hg (a + 1))
  rw [sub_neg, ← mul_assoc]
  exact mul_lt_mul_of_pos_right ((Nat.cast_lt.mpr (Nat.lt_succ_self a)).trans_le
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hk))) (by positivity)

variable [DecidableEq σ]

/-- Laplace expansion, with the first column in the derivative ideal. -/
theorem expose_det {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) (WP σ s K)}
    (h : ∀ i j, Bounds p L d (M i j)) (hc : ∀ i, Exposure p L d r f (M i 0)) :
    Exposure p L ((n + 1 : ℝ) * d) r f M.det := by
  rw [Matrix.det_succ_column_zero, add_mul, one_mul]
  refine Exposure.sum fun i _ => ?_
  rw [mul_right_comm]
  refine (hc i).mul ?_
  have hm : Bounds p L (Fintype.card (Fin n) * d) (M.submatrix i.succAbove Fin.succ).det :=
    Bounds.det fun _ _ => h _ _
  rw [Fintype.card_fin] at hm
  simpa only [map_pow, map_neg, map_one] using hm.C_mul ((-1 : K) ^ i.val)

variable [CharP K p]

/-- Eliminate one tangent with the Wronskian of successive high derivatives.
Only the derivative orders in column zero are charged. -/
theorem eliminate (hkl : k.val = l.val + 1) (i : σ) (hg : g ≠ 0)
    (hd : Bounds p L (a * P[k]) g) (hx : Exposure p L (a * P[k]) r f g) :
    ∃ q, q ≠ 0 ∧ Bounds p L (jump a * P[k]) q ∧
      Exposure p L (jump a * P[k]) (r + a * P[l]) f q ∧
      D p i k q = 0 ∧ ∀ j, D p j k g = 0 → D p j k q = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hg (vanishD i (by omega) hd.en)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] g)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) g n hne hkill
  have hM (x y : Fin (n + 1)) : Bounds p L (a * P[k]) (M x y) :=
    ((hd.iterate i k y.val).iterate i l x.val)
  have hd' : ((n : ℝ) + 1) * (a * P[k]) ≤ jump a * P[k] := by
    rw [jump, Nat.cast_mul, Nat.cast_add_one, mul_assoc]
    gcongr
    omega
  refine ⟨M.det, hne', ?_, ?_, hz, ?_⟩
  · exact (Bounds.det hM).mono (by rw [Fintype.card_fin, Nat.cast_add_one]; exact hd')
  · refine (expose_det (r := r + a * P[l]) hM (fun x => ?_)).mono hd' le_rfl
    exact (hx.iterate i l x.val).mono le_rfl (by gcongr; omega)
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

theorem eliminate_set (hkl : k.val = l.val + 1) (hf : f ≠ 0)
    (hd : Bounds p L (a * P[k]) f) (t : Finset σ) :
    ∃ q, q ≠ 0 ∧ Bounds p L (jump^[t.card] a * P[k]) q ∧
      Exposure p L (jump^[t.card] a * P[k]) (jump^[t.card] a * P[l]) f q ∧
      ∀ i ∈ t, D p i k q = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨f, hf, by simpa, (Exposure.self _).mono (by positivity) (by positivity), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, hg', hx, hkill⟩ := ih
    obtain ⟨q, hq, hq', hx', hqi, hpres⟩ := eliminate hkl i hg hg' hx
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq, hq', hx'.mono le_rfl ?_, ?_⟩
    · rw [← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (double_le_jump _)) (by positivity)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

variable [NeZero s]

/-- A base tangent at any one variable can cost at most p^k in weight,
since the level-k tangent has already been killed. -/
theorem kill_base (hg : g ≠ 0) (hd : Bounds p L d g)
    (hx : Exposure p L d r f g) (h : ∀ i, D p i k g = 0) (t : Finset σ) :
    ∃ q, q ≠ 0 ∧ Bounds p L d q ∧ Exposure p L d (r + t.card * P[k]) f q ∧
      (∀ i, D p i k q = 0) ∧ ∀ i ∈ t, D p i 0 q = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨g, hg, hd, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨q, hq, hq', hx', htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hq he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, hne, hq'.iterate i 0 n, (hx'.iterate i 0 n).mono le_rfl ?_,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one, add_mul, one_mul, ← add_assoc]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

variable [PerfectRing K p] [Fintype σ]

local notation "b" => Fintype.card σ

/-- Descend one level. Multipliers have the degree bound at the old level
with the enlarged constant. The represented polynomial is a p-th power. -/
theorem descend (hkl : k.val = l.val + 1) (ha : jump^[b] a ≤ p)
    (hf : f ≠ 0) (hd : Bounds p L (a * P[k]) f) :
    ∃ g, g ≠ 0 ∧ Bounds p L (jump^[b] a * P[l]) g ∧
      Exposure p L (jump^[b] a * P[k]) ((b + 1 : ℝ) * P[k]) f (g ^ p) := by
  obtain ⟨q, hq, hq', hx, hkill⟩ := eliminate_set hkl hf hd Finset.univ
  rw [Finset.card_univ] at hq' hx
  obtain ⟨u, hu, hu', he, _, hbase⟩ := kill_base hq hq' hx
    (fun i => hkill i (Finset.mem_univ i)) Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ] at he
  refine ⟨g, (pow_ne_zero_iff (Fact.out (p := p.Prime)).ne_zero).mp hu, ?_,
    he.mono le_rfl ?_⟩
  · rw [hkl, pow_succ', mul_left_comm] at hu'
    exact hu'.root
  · rw [add_mul, one_mul, add_comm]
    refine add_le_add le_rfl ?_
    rw [hkl, pow_succ']
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)

end Consecutive.WittGrid.Projection
