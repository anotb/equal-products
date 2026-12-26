module

public import Runs.FinalBasic

@[expose] public section

/-! # Final finite-union argument for problem 388

The conclusions in this file have the exact right-hand sides of the
two finiteness questions. The explicit inputs carry the unreduced work. -/

namespace Consecutive.Final

open Ratio Filter Real

variable {a b : ℕ}

/-- Restrict to the orientation with the longer block first. -/
def LongBound (a b : ℕ) : Prop :=
  ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ, l ≤ k → x+k ≤ y → a * P x k ≠ b * P y l

theorem longBound_of_runs (ha : 0 < a) (hb : 0 < b)
    (hhigh : HighRuns) (hlow : LowRuns) : LongBound a b := by
  let U := log ↑(a*b)
  obtain ⟨B,hB,hhigh'⟩ := hhigh U
  have hlow' := hlow U (2*B+2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlow'
  filter_upwards [hhigh', eventually_log_y_upper ha hb B hB,
    eventually_ge_atTop N] with l h₁ h₂ h₃
  intro x k y hlk hxy heq
  have hU : singletonWeight x k y l ≤ U := log_simplePrimes_le ha hb heq
  have hx := h₁ x k y hlk hxy hU
  have hy := h₂ x k y hlk hx heq
  exact (hN k (h₃.trans hlk) x y l hlk hxy hy).not_ge hU

theorem fixed_right_finite (ha : 0 < a) (hb : 0 < b)
    (hpair : FixedPair a b) (hfixed : FixedExclusion b)
    (l : ℕ) (hl : 2 < l) :
    {(x,k,y,m) : ℕ × ℕ × ℕ × ℕ | m = l ∧ l ≤ k ∧ x+k ≤ y ∧
      a * P x k = b * P y l}.Finite := by
  obtain ⟨K,hK⟩ := fixed_right_bound ha hb hfixed hl
  let f := fun k : ℕ => fun z : ℕ × ℕ => (z.1,k,z.2,l)
  let A := fun k : ℕ => {(x,y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}
  have hs : (⋃ k ∈ Set.Icc l K, f k '' A k).Finite :=
    (Set.finite_Icc l K).biUnion fun k hk => (hpair k l hl hk.1).image (f k)
  refine hs.subset ?_
  rintro ⟨x,k,y,m⟩ ⟨rfl,hlk,hxy,heq⟩
  exact Set.mem_biUnion ⟨hlk, hK x k y hxy heq⟩ ⟨(x,y),⟨hxy,heq⟩,rfl⟩

/-- Assemble fixed lengths, one free length, and two free lengths. -/
theorem general_of_bound (ha : 0 < a) (hb : 0 < b)
    (hpair : FixedPair a b) (hfixed : FixedExclusion b) (hlong : LongBound a b) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hlong
  let A := fun l : ℕ => {(x,k,y,m) : ℕ × ℕ × ℕ × ℕ | m = l ∧ l ≤ k ∧ x+k ≤ y ∧
    a * P x k = b * P y l}
  have hf : (⋃ l ∈ Set.Ioo 2 L, A l).Finite :=
    (Set.finite_Ioo 2 L).biUnion fun l hl => fixed_right_finite ha hb hpair hfixed l hl.1
  refine ((finite_k_lt_l a b hb).union hf).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq⟩
  rcases lt_or_ge k l with hkl | hkl
  · exact Or.inl ⟨by omega, hxy, hkl, heq⟩
  have hlt : l < L := lt_of_not_ge fun h => hL l h x k y hkl hxy heq
  exact Or.inr (Set.mem_biUnion ⟨hl,hlt⟩ ⟨rfl,hkl,hxy,heq⟩)

/-- The general finiteness statement under the four indicated inputs. -/
theorem erdos_388_general_of_inputs (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hpair : FixedPair a b) (hfixed : FixedExclusion b)
    (hhigh : HighRuns) (hlow : LowRuns) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  general_of_bound ha hb hpair hfixed (longBound_of_runs ha hb hhigh hlow)

/-- The main finiteness statement, with both lengths at least four. -/
theorem erdos_388_of_inputs (hpair : FixedPair 1 1) (hfixed : FixedExclusion 1)
    (hhigh : HighRuns) (hlow : LowRuns) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  refine (erdos_388_general_of_inputs 1 1 zero_lt_one zero_lt_one hpair hfixed hhigh hlow).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq⟩
  exact ⟨by omega, by omega, hxy, congrArg (fun t : ℕ => 1*t) heq⟩

end Consecutive.Final
