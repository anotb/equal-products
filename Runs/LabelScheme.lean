module

public import Runs.LabelSelectors
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords

/-! The order budgets in the two-variable and one-variable arguments. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ Z K N : Type} {k a b : ℕ}

def side (k : ℕ) := k / 12 + 1

def singleSide (k : ℕ) := k / 6 + 1

abbrev Rest (Z : Type) (k : ℕ) := Mon Z (k/2)

lemma card_rest [Fintype Z] (k : ℕ) :
    Fintype.card (Rest Z k) = (k/2 + Fintype.card Z).choose (Fintype.card Z) := Mon.card

lemma side_bound (k : ℕ) : k+1 ≤ 12 * side k := by unfold side; omega

lemma single_bound (k : ℕ) : k+1 ≤ 6 * singleSide k := by unfold singleSide; omega

def splitPow (i j : σ) {m : ℕ} (d : Fin (m*m)) : σ →₀ ℕ :=
  Finsupp.single i (d.val % m) + Finsupp.single j (d.val / m)

lemma split_degree (i j : σ) (d : Fin (side k * side k)) :
    (splitPow i j d).degree ≤ 2 * (k / 12) := by
  have hp : 0 < side k := Nat.zero_lt_succ ..
  have hu := Nat.mod_lt d.val hp
  have hv := (Nat.div_lt_iff_lt_mul hp).mpr d.isLt
  rw [splitPow,map_add,Finsupp.degree_single,Finsupp.degree_single]
  unfold side at *
  omega

lemma emb_degree (e : Z ↪ σ) (d : Rest Z k) :
    (Finsupp.embDomain e d.val).degree ≤ k / 2 := by
  rw [Finsupp.embDomain_eq_mapDomain,Finsupp.degree_mapDomain]
  exact d.le

/-- Mixed-radix indexing makes a single Vandermonde matrix suffice for
all pairs of exponents. The other exponents form a separate wire. -/
def double (k : ℕ) (i j : σ) (hij : i ≠ j) (e : Z ↪ σ)
    (hi : i ∉ Set.range e) (hj : j ∉ Set.range e) :
    Scheme σ (Rest Z k) (side k * side k) k where
  pow := splitPow i j
  rem := fun u => Finsupp.embDomain e u.val
  index := fun d => d i + side k * d j
  tail := fun d u => ∀ z, d (e z) = u.val z
  small := by
    intro a b c u
    simp only [map_add]
    have ha := split_degree i j a
    have hb := split_degree i j b
    have hc := split_degree i j c
    have hu := emb_degree e u
    omega
  count := by
    intro a b c u
    simp only [splitPow,Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm,
      Finsupp.embDomain_of_notMem_range _ _ _ hi,Finsupp.embDomain_of_notMem_range _ _ _ hj]
    simp only [Nat.mul_add]
    have h₁ := Nat.mod_add_div a.val (side k)
    have h₂ := Nat.mod_add_div b.val (side k)
    have h₃ := Nat.mod_add_div c.val (side k)
    omega
  exact := by
    intro a b c u v
    have h₁ (z : Z) : e z ≠ i := fun he => hi ⟨z,he⟩
    have h₂ (z : Z) : e z ≠ j := fun he => hj ⟨z,he⟩
    simp only [splitPow,Finsupp.add_apply,Finsupp.single_eq_of_ne (h₁ _),
      Finsupp.single_eq_of_ne (h₂ _),Finsupp.embDomain_apply_self,zero_add]
    exact ⟨fun h => (Mon.ext (Finsupp.ext h)).symm, by rintro rfl; simp⟩

/-- One moving coordinate. -/
def single (k : ℕ) (i : σ) (e : Z ↪ σ) (hi : i ∉ Set.range e) :
    Scheme σ (Rest Z k) (singleSide k) k where
  pow := fun d => Finsupp.single i d.val
  rem := fun u => Finsupp.embDomain e u.val
  index := fun d => d i
  tail := fun d u => ∀ z, d (e z) = u.val z
  small := by
    intro a b c u
    simp only [map_add,Finsupp.degree_single]
    have hu := emb_degree e u
    unfold singleSide at *
    omega
  count := by
    intro a b c u
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.embDomain_of_notMem_range _ _ _ hi,add_zero]
  exact := by
    intro a b c u v
    have h₁ (z : Z) : e z ≠ i := fun he => hi ⟨z,he⟩
    simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne (h₁ _),
      Finsupp.embDomain_apply_self,zero_add]
    exact ⟨fun h => (Mon.ext (Finsupp.ext h)).symm, by rintro rfl; simp⟩

theorem Scheme.last_le {q : ℕ} (s : Scheme σ Z q k) (i : Fin q × Z) :
    (s.last i).degree ≤ k := by
  have h := s.small i.1 i.1 i.1 i.2
  rw [map_add] at h
  exact (Nat.le_add_left ..).trans h

variable [Field K]

theorem double_tags {x : N → σ → K} {d f : Finset K}
    (i j : σ) (hij : i ≠ j) (e : Z ↪ σ)
    (hi : i ∉ Set.range e) (hj : j ∉ Set.range e)
    (hd : ∀ n, x n i ∈ d) (hf : ∀ n, x n j ∈ f)
    (hinj : Function.Injective (fun n => (x n i,x n j)))
    (ha : d.card * (k+1) ≤ a) (hb : f.card * (k+1) ≤ b) :
    Select k x (fun _ => grid (a := a) (b := b) (X i) (X j))
      (double k i j hij e hi hj).first :=
  select_grid i j hd hf hinj ha hb
    (fun t : Fin (side k * side k) => t.val % side k)
    (fun t => t.val / side k)

theorem single_tags {x : N → σ → K} {d : Finset K}
    (i : σ) (e : Z ↪ σ) (hi : i ∉ Set.range e)
    (hd : ∀ n, x n i ∈ d)
    (hinj : Function.Injective (fun n => x n i))
    (ha : d.card * (k+1) ≤ a) :
    Select k x (fun _ (z : Fin a) => X i ^ z.val) (single k i e hi).first :=
  select_axis i hd hinj ha Fin.val

theorem build_reader {V R U : Type} {q : ℕ} [Fintype V] [Fintype R] [Finite σ]
    [CharZero K] {x : N → σ → K} (s : Scheme σ U q k)
    {w : V → MvPolynomial σ K} {r : N → R → MvPolynomial σ K}
    (hw : Select k x (fun _ => w) s.first)
    (hr : StackBound.HasLeftInv (ordinary k x r)) :
    ∃ S : Reader N (Fin q) U (Mon σ k) V R K, S.good (jetProbe k x w r) :=
  s.reader_exists (c := fun i => (i.val : K))
    (fun _ _ h => Fin.ext (Nat.cast_injective (R := K) h)) hw
    (select_rows hr s.last s.last_le)

end Consecutive.Label
