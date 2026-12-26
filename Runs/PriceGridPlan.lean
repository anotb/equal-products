module

public import Runs.PriceGrid

/-! One arithmetic plan on a rectangular array of target offsets. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial Filter
open scoped Classical

namespace Grid

variable {K σ Z : Type} {P : ProbeParameters} [Field K] [NumberField K]
  [Fintype σ] [DecidableEq σ]
variable {m n j k T : ℕ} {x : P.I × P.Target → σ → ℤ}
  {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}

open Label

variable [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target]
variable [Fintype Z]

omit [DecidableEq σ] [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target]
    [Fintype Z] in
theorem matched (p : Pair σ Z) {primes : Finset ℕ}
    (hc : ∀ q ∈ primes, ∃ i, i ≠ P.star ∧ P.prime i = q)
    (hi : PrimeTransport.Integral P x) (ht : j + P.prec T ≤ k + 1) :
    Readout.Matches P T (integralMod K P) primes (tags (P := P) K p m n j k x) (rows (P := P) K k T I f x) := by
  refine (Rank.Moving.on_grid (P := P) K j k T I x (axes p m n j ℤ) f).matches ht ?_
  intro q hq w
  obtain ⟨i,hne,rfl⟩ := hc q hq
  refine ⟨⟨i,hne⟩, fun _ _ h => integralMod_local h w.val, fun l t => ?_⟩
  have hs : 0 < P.s := lt_of_lt_of_le (by norm_num) P.s_lo
  have h := dvd_trans (dvd_pow_self (P.prime i : ℤ) hs.ne') (hi.cong i hne l t)
  exact (Int.modEq_iff_dvd.mpr h).symm

variable {v : σ → ℝ} {Γ g c β ρ δ : ℝ} {primes : Finset ℕ}

def otherCharge (Z : Type) (c ρ δ : ℝ) : ℝ :=
  basisCost Z c ρ δ (radix c ρ δ)

set_option maxHeartbeats 240000 in
theorem possible
    (p : Pair σ Z) (hN : m*n = Nat.card P.Target)
    (plan : Decode.Plan Γ g c β ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hK : k = ⌊ρ*T⌋₊) (hj : j = k/2)
    (hd : 0 < δ) (hi : δ ≤ m * v p.i) (hy : δ ≤ n * v p.j)
    (he : ∀ z, δ ≤ v (p.e z)) (hb : m * v p.i + n * v p.j ≤ β)
    (hx : ∀ i, p.Panel (points (P := P) K x i) m n)
    (hc : ∀ q ∈ primes, ∃ i, i ≠ P.star ∧ P.prime i = q)
    (hInt : PrimeTransport.Integral P x)
    (hρ : P.σ.rho ≤ ρ/2)
    (hfee : Numeric.channelFloor P.σ.S (log 1296) (otherCharge Z c ρ δ) ≤ P.σ.n)
    (cert : Readout.Certified T (rows (P := P) K k T (Decode.sets hv Γ g c T) f x)
      (fun i j => (x i j : 𝓞 K)))
    {a : ℝ} {d : ℤ}
    (bud : Readout.Entries T (tags (P := P) K p m n j k x)
      (rows (P := P) K k T (Decode.sets hv Γ g c T) f x) a d)
    (ho : Nat.card (Mon σ k) ≤ T^(2*Fintype.card σ))
    (hu : Nat.card (Box (m*(j+1)) (n*(j+1))) ≤ T^6)
    (hr : Nat.card (Decode.Row (Decode.sets hv Γ g c T)) ≤ T^(2*Fintype.card σ+1)) :
    Nonempty (Readout.Plan P T (fun i j => (x i j : 𝓞 K)) (integralMod K P) primes
      (2*Fintype.card σ) 6 (2*Fintype.card σ+1)) := by
  have hcpl := coupled (K := K) (P := P) (x := x) (f := f)
    (I := Decode.sets hv Γ g c T) (T := T) (j := j) (k := k) (m := m) (n := n) p
  obtain ⟨Q, hQ⟩ := p.supply (P := P) (k := k) (j := j) (T := T) (m := m) (n := n) (M := MvPolynomial.map (Int.castRingHom K) f) plan hΓ hv hv' hT hK hj hd hi hy he hb hx hcpl
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hi)
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hy)
  have hrad : 0 < radix c ρ δ := radix_pos plan hd
  have : NeZero (nPair m n j) := ⟨by unfold nPair; positivity⟩
  have : NeZero (radix c ρ δ) := ⟨hrad.ne'⟩
  have : NeZero (side j * side j) := ⟨by unfold side; positivity⟩
  exact ⟨{
    vars := σ, U := Box (m*(j+1)) (n*(j+1)), H := Decode.Row (Decode.sets hv Γ g c T)
    order := k, W := tags (P := P) K p m n j k x
    S := rows (P := P) K k T (Decode.sets hv Γ g c T) f x
    cert := cert
    a := m*(j+1), b := n*(j+1), u := 2
    J := Fin (side j * side j), Y := Rest Z j
    C := Fin (nPair m n j), F := FibreCount Z c ρ δ (radix c ρ δ) j
    dims := Rank.Moving.plan (P := P) (J := k) (j := j) K x p.i p.j hN (by omega)
    Q := Q, read := hQ
    c := log 1296, f := otherCharge Z c ρ δ
    hc := pair_cost j hN, hf := basis_charge Z c ρ δ (radix c ρ δ) j
    hfee := Numeric.channel_floor _ hfee
    matchCols := matched (m := m) (n := n) (K := K) (P := P) p hc hInt (Numeric.prec_le _ _ hρ hK hj)
    x := a, d := d, bud := bud
    orders := ho, tags := hu, rows := hr }⟩

end Grid

end Consecutive.Price
