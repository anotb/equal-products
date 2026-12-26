module

public import Runs.PriceReadout

/-! The transport family supplies the same kernels as the certified
reader. Apply both rank estimates before selecting a residue price. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Rank Consecutive.Decode
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Filter

attribute [local instance] s_ne_zero

namespace Readout

variable {P : ProbeParameters} {K : Type} [Field K] [NumberField K] {T : ℕ}
  {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
  {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}
variable (r : PrimeTransport.Readers P T v E)
variable {O U H : Type} [Fintype O] [DecidableEq O] [Fintype U] [Fintype H]
    [Finite P.I] [Fintype P.Target] [DecidableEq P.Target]

variable {Axis : Type} [Fintype Axis] {M : Fin P.σ.n → Axis → ℤ}

/-- The algebraic certificate is tested after reduction by each
Witt-valued homomorphism. -/
def Certified (T : ℕ) (S : Rows P H O (𝓞 K))
    (z : P.I × P.Target → Axis → 𝓞 K) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p P.s (ZMod p)),
    SimCert (fun i x => φ (z i x)) (rowsMap S (W.base.comp φ)) false (Prod.mk P.star)
      (P.σ.Cstar * T * (p : ℝ)^(P.s-1)) (P.σ.rho * T * (p : ℝ)^(P.s-1))

/-- Tag ranks are evaluated on the selected helper groups. -/
def SmallTags (J : Tags P O U (𝓞 K)) (Ns : ℝ) (A : Finset (Helpers P)) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
    TagBound (tagsMap J red P.star) P.σ.n P.σ.B Ns ∧
    TagBound (chosen A (fun i : Helpers P => tagsMap J red i.val)) P.σ.n P.σ.B Ns

theorem eventual_trials (g : Stage) (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x)
    (cert : Certified T S z)
    (A : Finset (Helpers P)) (hA : A.Nonempty) {Ns c : ℝ}
    (tags : SmallTags J Ns A) (hc : g.a * P.σ.beta * P.σ.lam = 100*c)
    (x u : ℝ) :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (_ : 𝓞 K →+* W p P.s (ZMod p)),
      ∃ q : Trial g (old r J S A) (fresh r J S) x (log (Nat.card (Channels P.σ.n r.b.D)))
        u (log Ns) (P.σ.n * P.σ.S^5) (c * P.X) p,
        Nat.card q.F ≤ p^e := by
  obtain ⟨e, hgrowth⟩ := r.growth
  refine ⟨e, ?_⟩
  unfold Certified at cert
  unfold SmallTags at tags
  filter_upwards [hgrowth, r.split, r.read (Alt := Bool) (R := H) (C := O) mom z expr,
    cert, tags] with p hsize hsplit hread hcert htags
  intro hp φ
  let red := W.base.comp φ
  obtain ⟨D, hd, hself⟩ := hread φ (rowsMap S red) false (hcert φ)
  obtain ⟨hb,hb'⟩ := htags red
  have hcold := hsplit φ (fun _ : P.Target => P.star) id
  have hhelper := hsplit φ (fun i : ↥A × P.Target => i.1.val.val) Prod.snd
  have haz : P.σ.n * log (Nat.card (r.Q p).V) ≤
      P.σ.n * log (Nat.card (r.Q p).B) + P.σ.n * P.σ.S ^ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (r.aspect p) (Nat.cast_nonneg P.σ.n)]
  let q := Trial.of_tests (m := r.b.minus) (l := r.b.plus)
    (f := r.b.left φ) (g := r.b.right φ v P.star)
    (g' := fun i : Helpers P => r.b.right φ v i.val)
    (D := D) (π := (r.Q p).π)
    (R := routeMap r red P.star)
    (R' := fun i : Helpers P => routeMap r red i.val)
    (W := tagsMap J red P.star)
    (W' := fun i : Helpers P => tagsMap J red i.val)
    (P := fun t => rowsMap S red (P.star,t) false)
    (P' := fun i t => rowsMap S red (i.val,t) false - rowsMap S red (i.val,t) true)
    (a := 1) (b := 1) g x u (P.σ.n * P.σ.S^5) red (old r J S A) (fresh r J S)
    hA (by rw [one_smul]; exact old_map ..) (by rw [one_smul]; exact fresh_map ..)
    (Rank.of_scale P.σ) hc hb hb' hcold hhelper
    (r.b.project_left φ) (r.b.project_right φ v P.star)
    (fun i => r.b.project_right φ v i.val)
    hself (fun e i t => hd e i.val t true) haz
  exact ⟨q, hsize⟩

end Readout

end Consecutive.Price
