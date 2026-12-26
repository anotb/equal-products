module

public import Runs.ProjPull

/-!
# Residual splitting after a linear coordinate change

No assumption on the determinant is needed here. Invertibility is
relevant to constructing the integer labels, not to degree estimates.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid

variable {σ : Type*} [DecidableEq σ] {K : Type} [Field K]
  {p m L J B B' k l : ℕ} {w : σ → ℝ} {x y : σ} {e dx dy : ℝ}
  {f : WP Bool (m+1) K} {Q : Bool → MvPolynomial σ ℤ}

/-- A bound on both individual degrees after the coordinate substitution,
with no cost in any other coordinate. -/
structure AxisCosts (Q : Bool → MvPolynomial σ ℤ) (x y : σ) (dx dy : ℝ)
    (k l : ℕ) : Prop where
  sideX : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    Deg (onlyRow x) a (Q false) ∧ Deg (onlyRow x) b (Q true) ∧ dx*a + dy*b ≤ k
  sideY : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    Deg (onlyRow y) a (Q false) ∧ Deg (onlyRow y) b (Q true) ∧ dx*a + dy*b ≤ l
  rest : ∀ v : σ → ℝ, ∀ i, Deg (outside x y v) 0 (Q i)

theorem AxisCosts.standard (hxy : x ≠ y)
    (hX : Q false = X x) (hY : Q true = X y)
    (hx : dx ≤ k) (hy : dy ≤ l) : AxisCosts Q x y dx dy k l := by
  refine ⟨⟨1,0,zero_le_one,le_rfl,?_,?_,by simpa⟩,
    ⟨0,1,le_rfl,zero_le_one,?_,?_,by simpa⟩, fun v i => ?_⟩
  · rw [hX]; exact Deg.X (by simp [onlyRow])
  · rw [hY]; exact Deg.X (by simp [onlyRow, Ne.symm hxy])
  · rw [hX]; exact Deg.X (by simp [onlyRow,hxy])
  · rw [hY]; exact Deg.X (by simp [onlyRow])
  · cases i
    · rw [hX]; exact Deg.X (by simp [outside])
    · rw [hY]; exact Deg.X (by simp [outside])

def linear (x y : σ) (a b : ℤ) : MvPolynomial σ ℤ :=
  C a * X x + C b * X y

omit [DecidableEq σ] in
theorem linear_deg {d : ℝ} (hx : w x ≤ d) (hy : w y ≤ d) (a b : ℤ) :
    Deg w d (linear x y a b) :=
  ((Deg.X hx).C_mul _).add ((Deg.X hy).C_mul _)

theorem AxisCosts.mix {a b : Bool → ℤ} (hQ : ∀ i, Q i = linear x y (a i) (b i))
    (hx : dx + dy ≤ k) (hy : dx + dy ≤ l) : AxisCosts Q x y dx dy k l := by
  have he (z : σ) (i : Bool) : Deg (onlyRow z) 1 (Q i) := by
    rw [hQ]
    exact linear_deg (by unfold onlyRow; split <;> simp)
      (by unfold onlyRow; split <;> simp) _ _
  refine ⟨⟨1,1,zero_le_one,zero_le_one,he _ _,he _ _,by simpa⟩,
    ⟨1,1,zero_le_one,zero_le_one,he _ _,he _ _,by simpa⟩, fun v i => ?_⟩
  rw [hQ]
  exact linear_deg (by simp [outside]) (by simp [outside]) _ _

variable [Fact p.Prime] [CharP K p]

theorem decomp_axes (hf : TwoBounds p dx dy e f)
    (hxy : x ≠ y) (hw : ∀ i, 0 ≤ w i) (hQ : AxisCosts Q x y dx dy k l)
    (hL : k < (L+1)*B) (hJ : l < (J+1)*B') :
    Decomp p w ((B*w x + B'*w y + e*max (w x) (w y)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (fun i : Fin (L+1) × Fin (J+1) =>
        project p m (X x ^ (i.1.val * B) * X y ^ (i.2.val * B'))) (pull p Q f) := by
  have hx : Deg (scaledWt p (onlyRow x)) (k * (p:ℝ)^m) (pull p Q f) := by
    obtain ⟨a,b,ha,hb,hx,hy,h⟩ := hQ.sideX
    exact (pull_two hf ha hb hx hy).mono (by gcongr)
  have hy : Deg (scaledWt p (onlyRow y)) (l * (p:ℝ)^m) (pull p Q f) := by
    obtain ⟨a,b,ha,hb,hx,hy,h⟩ := hQ.sideY
    exact (pull_two hf ha hb hx hy).mono (by gcongr)
  have hd : Deg (scaledWt p (outside x y w)) (0 * (p:ℝ)^m) (pull p Q f) := by
    simpa using pull_two hf le_rfl le_rfl (hQ.rest w false) (hQ.rest w true)
  have h := decomp_bases (Fact.out : p.Prime).pos hxy hw
    (powerBlocks_degree (K:=K)) (powerBlocks_degree (K:=K)) hL hJ hx hy hd
    (pull_energy _ hf.en)
  simp only [add_zero] at h
  simp_rw [← powerBlocks_table, project_blockTable]
  exact h

end Consecutive.Detect
