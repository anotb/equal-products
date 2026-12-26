module

public import Runs.WittCut
import OAI.NumberTheory.ABC.Count.Main

/-!
# Simultaneous contact with a growing family of shared factors

In the count the unknowns use a rectangle with sides u B and v B.
Each mark pair contributes two tests, both on a square of side 400 B.
The number of positive slots m depends on Q, irrespective of u and v.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {ι K : Type} [Fintype ι] [Field K] {m p Q B u v : ℕ}

private theorem dimension {e d n : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hB : 0 < B)
    (he : Q * e < d) (hn : n * (2 * 400^2) ≤ Q * (u*v)) :
    n * (2 * (e * ((400 * B) * (400 * B)))) < d * ((u * B) * (v * B)) := by
  calc
    _ = (n * (2 * 400^2)) * e * (B * B) := by ring
    _ ≤ (Q * (u*v)) * e * (B*B) := by gcongr
    _ = (Q * e) * ((u * B) * (v * B)) := by ring
    _ < d * ((u * B) * (v * B)) := Nat.mul_lt_mul_of_pos_right he (by positivity)

private theorem energy_of_good (e : Exps Bool (m+1)) (h : regular p B e) :
    weight (energy p) e ≤ 202 * m * B := by
  calc
    _ ≤ _ := energy_bound _
    _ ≤ m * (202 * (B:ℝ)) := by
      gcongr
      linarith only [(abs_le.mp (h false)).2, (abs_le.mp (h true)).2]
    _ = _ := by ring

private theorem row_of_good (e : Exps Bool (m+1)) (h : regular p B e) (i : Bool)
    {t : ℕ} (ht : e (i,0) < t * B) :
    weight (row p i) e ≤ (t + 101) * B := by
  rw [row_weight]
  have ht' : (e (i,0) : ℝ) < t * (B:ℝ) := by exact_mod_cast ht
  linarith only [ht', (abs_le.mp (h i)).2]

variable [Fact p.Prime] [CharP K p]

/-- For a given number of slots, solve the simultaneous coefficient tests. -/
theorem simultaneous
    (hm : m = slots 2 100 Q)
    (hu : 0 < u) (hv : 0 < v) (hB : 0 < B)
    (hM : m ^ 3 * p ^ m ≤ B)
    (hcard : Fintype.card ι * (2 * 400^2) ≤ Q * (u*v))
    (z : ι → Bool → W p (m+1) K) :
    ∃ f : WP Bool (m+1) K, f ≠ 0 ∧
      Deg (row p false) ((u + 101) * B) f ∧
      Deg (row p true) ((v + 101) * B) f ∧
      Deg (energy p) (202 * m * B) f ∧
      ∀ i, Low (baseWt false) (97*B) (shared p (shift (z i) f)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨cut, ok, bad, hsize, hE, hrow⟩ :=
    grid (α:=Bool) (Q:=Q) hp (by decide : 0 < 100) hm hM
  obtain ⟨U, hU, hinput⟩ := rectangle ok (u*B) (v*B)
  obtain ⟨V, hV, houtput⟩ := rectangle bad (400*B) (400*B)
  have hdim : Fintype.card (ι × Bool × V) < U.card := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hU, hV]
    exact dimension hu hv hB hsize hcard
  let ℓ : ι × Bool × V → WP Bool (m+1) K →ₗ[K] K :=
    fun (i,j,e) => (lcoeff K e.val).comp (test p B (z i) j)
  obtain ⟨f, hf, hsupp, hkill⟩ := OAI.NumberTheory.ABC.Count.solve hdim ℓ
  have hg : OnSupp (regular p B) f := by
    intro e he
    simpa only [regular,Nat.cast_ofNat] using hrow _ ((hinput _).mp (hsupp he)).1
  have hen : Deg (en p) cut f := by
    intro e he
    rw [en_above, hE]
    exact Or.inl ((hinput _).mp (hsupp he)).1
  have hbox : ∀ e : Exps Bool (m+1), weight (en p) e ≤ cut →
      e (false,0) < 400*B → e (true,0) < 400*B → e ∈ V ∨ regular p B e := by
    intro e he hx hy
    rw [en_above, hE] at he
    rcases he with h|h
    · right
      simpa only [regular,Nat.cast_ofNat] using hrow _ h
    · left
      exact (houtput _).mpr ⟨h,hx,hy⟩
  refine ⟨f,hf,?_,?_,?_,fun i => low_of_tests hB hbox (z i) hen ?_⟩
  · exact fun e he => row_of_good e (hg _ he) false ((hinput e).mp (hsupp he)).2.1
  · exact fun e he => row_of_good e (hg _ he) true ((hinput e).mp (hsupp he)).2.2
  · exact fun e he => energy_of_good e (hg _ he)
  · exact fun j e he => hkill (i,j,⟨e,he⟩)

end Consecutive.WittGrid
