module

/- Adapted from OpenAI, openai/math at 25d68c071b48, Apache 2.0.
   Source: OAI.NumberTheory.EffectiveVojta.Obstruction.NetworkExistence. Changes in this development
   permit simultaneous target labels, repeated helper primes, and prime
   sizes starting at the actual Hermite node threshold. -/

public import Runs.TransportBuffered
import Runs.TransportTranslationPath
import Runs.TransportSchedule
import OAI.NumberTheory.ABC.Transport.ExpansionMain
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

-- The initial scale uses a factor of 1000.
private def start := 1000 * P.σ.S ^ 196

private structure Plan where
  hub : ℝ
  pad : ℝ
  hub_grid : ∃ j, hub = Expansion.level P.s (start P) j
  pad_grid : ∃ j, pad = Expansion.level P.s hub j
  hub_lo : P.σ.S ^ 214 ≤ hub
  hub_hi : hub ≤ 2 * P.σ.S ^ 214
  pad_lo : span P 300 ≤ pad
  pad_hi : pad ≤ 2 * span P 300

private theorem plan : Nonempty (Plan P) := by
  have first : 0 < start P ∧ start P ≤ P.σ.S ^ 214 := by
    scl unfold [start] only [P.σ.hS]
  obtain ⟨hub, grid, lo, hi⟩ := cross P first.1 first.2
  have second : 0 < hub ∧ hub ≤ span P 300 := by
    scl unfold [span] only [scale_bounds P, lo, hi]
  obtain ⟨pad, grid', lo', hi'⟩ := cross P second.1 second.2
  exact ⟨⟨hub, pad, grid, grid', lo, hi, lo', hi'⟩⟩

-- Leakage bound on an ordinary expansion beginning at u.
private def leakage (u : ℝ) := exp (-u / (64 * P.s))

private lemma leak_start : leakage P (start P) ≤ exp (-P.σ.lam * P.σ.B) := by
  scl unfold [leakage, start, Scale.lam, Scale.B] only [P.s_lo, P.s_hi]

private lemma size_minus :
    log (Fintype.card (Box P.s (start P))) ≤ P.σ.B := by
  refine (boxTheorems.log_card (s_min P) ?_).trans ?_
  all_goals scl unfold [start, Scale.B] only [P.s_lo, P.s_hi, P.σ.hS]

private lemma start_big : (P.σ.S ^ 8)^8 ≤ start P := by
  scl unfold [start] only [P.σ.hS]

variable {P} (r : Plan P)

namespace Plan

private lemma pad_le : r.pad ≤ P.H := by
  scl unfold [span] only [scale_bounds P, r.pad_hi]

private lemma hub_big : (P.σ.S ^ 8)^8 ≤ r.hub := by
  scl only [P.σ.hS, r.hub_lo]

private lemma size_plus :
    log (Fintype.card (Box P.s r.hub)) ≤ P.σ.cmask * P.σ.B := by
  refine (boxTheorems.log_card (s_min P) ?_).trans ?_
  all_goals
    scl unfold [Scale.cmask, Scale.B] only [P.s_lo, P.s_hi, r.hub_lo, r.hub_hi]

private lemma second_leak :
    leakage P r.hub + translationBound P + leakage P r.hub ≤ error P / 4 := by
  scl unfold [error, leakage, translationBound, Scale.kappa, Scale.B] only [P.s_lo, P.s_hi, r.hub_lo]

private lemma first_cost (C : Setup P) (i : Label P) :
    C.q * r.hub * exp (start P) ≤ C.rate i := by
  scl unfold [start, span] only [scale_bounds P, r.hub_lo, r.hub_hi, C.q_pos, C.rate_lo i]

private lemma outward_cost (C : Setup P) (i : Label P) :
    C.q * r.pad * exp r.hub ≤ leakage P r.hub * C.rate i := by
  scl unfold [span, leakage] only
    [scale_bounds P, r.hub_lo, r.hub_hi, r.pad_lo, r.pad_hi, C.q_pos, C.rate_lo i]

end Plan

/-! ## Assembling on common lists -/

section

variable {C : Setup P} {e : ℕ}

-- The second leg for one channel. We can pad the index set to
-- synchronize lengths. The outer ride, to the pad scale and back,
-- does not depend on label or channel.
private theorem second_leg (M : CentralTransport C r.pad e) {k : ℕ}
    (hub : Fin k × M.I → Mask P)
    (outer : Ride C.W hub (fun j => (M.mask j.2).val)
      (C.q * r.pad * exp r.hub) (leakage P r.hub))
    (y : Label P → ℤ) (hy : Admissible P y) :
    CongruentTransport C (fun _ => hub) (fun i j => central P.s (y i) * (M.mask j.2).val)
      (error P / 4) := by
  have forward := CongruentTransport.of_trip outer.forward (r.outward_cost C)
  have middle : CongruentTransport C
      (fun _ (j : Fin k × M.I) => (M.mask j.2).val)
      (fun i j => central P.s (y i) * (M.mask j.2).val) (translationBound P) :=
    CongruentTransport.batch fun _ => M.trip y hy
  exact (forward.trans middle).mono ((le_add_of_nonneg_right (exp_pos _).le).trans r.second_leak)

-- Box expansion with a common index set.
private abbrev Expands (C : Setup P) (u v : ℝ) (n : ℕ) :=
  Shuttle C.W (fun g : Box P.s u => g.val) (fun g : Box P.s v => g.val)
    (C.q * v * exp u) (leakage P u) n

private theorem realize (M : CentralTransport C r.pad e)
    {m n : ℕ} (first : Expands C (start P) r.hub m) (outer : Expands C r.hub r.pad n)
    {y : Label P → (P.Target × Fin P.σ.n) → ℤ} (hy : ∀ j, Admissible P (fun i => y i j))
    (extra : ℕ) (h : 0 < extra) :
    ∃ net : Buffered P r.pad C.T C.W y, extra ∣ Fintype.card net.D ∧
      Fintype.card net.D ≤ extra * (m * n * C.q ^ e) := by
  classical
  let D := Fin (extra * (m * n)) × M.I
  have size : Fintype.card D = extra * (m * n * Fintype.card M.I) := by
    simp [D, Nat.mul_assoc]
  let : NeZero (extra * (m * n)) := ⟨(Nat.mul_pos h (Nat.mul_pos first.pos outer.pos)).ne'⟩
  have dm : m ∣ Fintype.card D := by
    rw [size]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right m n) _) _
  have dn : n ∣ Fintype.card D := by
    rw [size]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left n m) _) _
  obtain ⟨minus, even_minus⟩ := EvenFibers.exists_of_dvd (first.left.trans dm)
  obtain ⟨plus, even_plus⟩ := EvenFibers.exists_of_dvd (first.right.trans dm)
  obtain ⟨via, good⟩ := (first.ride dm even_minus even_plus).forward
  have pad : EvenFibers (fun i : D => M.mask i.2) := M.even.comp EvenFibers.snd
  have rr := outer.ride dn even_plus pad
  choose leg paid cong using fun j =>
    second_leg r M (fun i => (plus i).val) rr (fun i => y i j) (hy j)
  obtain ⟨back, hb⟩ := rr.backward
  have fee : error P ≤ 1 := by
    scl unfold [error, Scale.kappa, Scale.B] only [P.σ.hS]
  have hb' : leakage P r.hub ≤ error P / 4 :=
    (le_add_of_nonneg_left (add_nonneg (exp_pos _).le (exp_pos _).le)).trans r.second_leak
  have fee' (i : P.I) : error P / 4 * C.rate i ≤ allowance P C.T i / 4 := by
    change _ ≤ C.rate i / 4
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (C.rate_pos i).le fee) (by norm_num)
  refine ⟨{
    start := start P
    hub := r.hub
    D := D
    size_minus := size_minus P
    size_plus := r.size_plus
    minus := minus
    plus := plus
    buffer := fun i => M.mask i.2
    minus_even := even_minus
    plus_even := even_plus
    buffer_even := pad
    via := via
    outward := fun i j => leg j i
    back := back
    via_good i := good.mono (r.first_cost C i) (leak_start P)
    outward_good i j := (paid j i).mono (fee' i) le_rfl
    back_good i := hb.mono ((r.outward_cost C i).trans
      ((mul_le_mul_of_nonneg_right hb' (C.rate_pos i).le).trans (fee' i))) hb'
    outward_cong i _ j := cong j i
  }, ?_, size.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ M.card))⟩
  change extra ∣ Fintype.card D
  rw [size]
  exact dvd_mul_right .. 

end

/-! ## Invoking the construction at sufficiently large q -/

/-- Transport at simulation primes. -/
public theorem buffered_networks : BufferedExist := by
  intro P
  obtain ⟨r⟩ := plan P

  -- Expand from the initial scale to the intermediate scale and then to the padding scale.
  have apos : 0 < P.σ.a := by scl unfold [Scale.a] only [P.σ.hS]
  have ale : P.σ.a ≤ 1 / 4 := by scl unfold [Scale.a] only [P.σ.hS]
  have rad : (P.s : ℝ) ≤ P.σ.S ^ 8 := by scl only [P.s_hi, P.σ.hS]
  have rad' : 1 / P.σ.a ≤ P.σ.S ^ 8 := by scl unfold [Scale.a] only [P.σ.hS]
  obtain ⟨j, hj⟩ := r.hub_grid
  obtain ⟨k, hk⟩ := r.pad_grid
  obtain ⟨e₁, first⟩ := Expansion.proved P.s_lo apos ale rad rad' (start_big P) j hj
  obtain ⟨e₂, outer⟩ := Expansion.proved P.s_lo apos ale rad rad' r.hub_big k hk

  obtain ⟨e₃, med⟩ := middle P r.pad_lo r.pad_le
  refine ⟨r.pad, e₁ + e₂ + e₃, r.pad_lo, r.pad_hi, ?_⟩
  have huge : ∀ᶠ q : ℕ in atTop, exp (P.H^2) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [huge, first, outer] with q hq h₁ h₂
  intro T W y extra hex lo hi strong hsm
  obtain ⟨target, helpers, cong⟩ := hsm
  let C : Setup P :=
    { q := q, huge := hq, T := T, Tlo := lo, Thi := hi, W := W, strong := strong }
  obtain ⟨M⟩ := med C
  obtain ⟨m, hm, fm⟩ := h₁ W strong
  obtain ⟨n, hn, on⟩ := h₂ W strong
  have hy : ∀ j, Admissible P (fun i => y i j) := fun j =>
    ⟨target j, fun i h => helpers i h j, fun i h => cong i h j⟩
  obtain ⟨net, dv, size⟩ := realize r M fm on hy extra hex
  rw [pow_add, pow_add]
  exact ⟨net, dv, size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hn)))⟩

end Consecutive.IntegerProxy.PrimeTransport
