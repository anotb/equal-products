module

public import Runs.WittFixedIndex

/-!
# Producing the translated family and product identity simultaneously
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six Consecutive.Elim
open scoped Polynomial

variable {p m k l z n b C₀ W₀ D e : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy : ℝ} {f : WP Bool (m+1) K} {B : MvPolynomial Bool K}

theorem onSix_eval (T : Six → W p (m+1) K) (g : WP Bool (m+1) K) :
    waeval T (onSix p g) = waeval (fun i => T (five (coord i))) g := by
  simp [onSix,algHom_waeval]

theorem fixed_reach {S : Indices m} (hz : z ≤ k) (f : WP Bool (m+1) K)
    {α : Type} (T : α → Six → W p (m+1) K) (δ : α → ℤ)
    (X₀ Y₀ : W p (m+1) K) (hd : ∀ a, -(k : ℤ) ≤ δ a ∧ δ a ≤ k)
    (hx : ∀ a, T a (five (coord false)) = X₀ + δ a)
    (hy : ∀ a, T a (five (coord true)) = Y₀)
    (a b : α) (i : ShortIndex k z S)
    (hn : waeval (T a) (onSix p (fixedFamily p k S f (embed hz i))) ≠ 0) :
    ∃ j, waeval (T b) (onSix p (fixedFamily p k S f j)) ≠ 0 := by
  let j := (i.1.val : ℤ) + δ a - δ b
  have hj : j ∈ wide k := by
    have ha := hd a
    have hb := hd b
    have hi := i.1.isLt
    rw [wide_iff]
    unfold j
    omega
  refine ⟨(⟨j,hj⟩,i.2), ?_⟩
  rw [onSix_eval, fixedFamily_embed, atShift, waeval_shift_self] at hn
  rw [onSix_eval, fixedFamily, atShift, waeval_shift_self]
  apply ne_of_eq_of_ne _ hn
  apply waeval_congr
  intro r
  cases r
  · simp only [Pi.add_apply,horizontal, Bool.false_eq_true, ite_false, fixedShift_x,hx,j,
      Int.cast_sub,Int.cast_add]
    ring
  · simp [horizontal,hy]

theorem Packet.fixed_system [CharP K p]
    (h : Packet p b C₀ W₀ D z e dx dy (outer k) (positive l) f B)
    (hp : D < p) (hk : 0 < k) (hkp : k ≤ p) (hz : z ≤ k)
    (hn : (z+1)*D + k ≤ n) (t : K[X]) (ht : t.natDegree ≤ n)
    (κ : Bool → W p (m+1) K) :
    ∃ S : Indices m, ∃ g L R V,
      FixedSystem b C₀ W₀ D e n l dx dy hz κ t S g L R V := by
  obtain ⟨VX,VY,S,R,hx,hy,h0,herr,hS,hR,he⟩ := h.projected.fixed_sum hp hk hkp hn t ht
  let G := fixedFamily p k S f
  have hG (j : FixedIndex k S) :
      TwoBounds p dx dy C₀ (G j) ∧
      ∃ L, SixContact b W₀ (dx+2*W₀*(outer k).card) (dy+2*W₀*(positive l).card)
        (inner k) (positive l) κ (G j) L :=
    h.normalized (horizontal j.1.val) (inner_cover j.1.property) (positive_cover l)
      j.2.val (hS j.2.val j.2.property) κ
  choose L hL using fun j => (hG j).2
  refine ⟨S,G,L,R,fixedError t VX VY z,fun j => (hG j).1, hL,hR,herr,?_,?_⟩
  · exact he
  · exact fun T δ X₀ Y₀ => fixed_reach hz f T δ X₀ Y₀

end Consecutive.WittGrid
