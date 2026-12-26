module

public import Runs.LabelJet

/-! Hermite selectors and the local Vandermonde basis at the three readers. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N R U : Type} [Field K] {q k : ℕ}

def atom (K : Type) [CommSemiring K] (i : σ →₀ ℕ) (n n' : N) : MvPolynomial σ K :=
  if n = n' then monomial i 1 else 0

/-- A list of rows admits every specified monomial jet, supported on one label. -/
def Select [Fintype V] (k : ℕ) (x : N → σ → K) (w : N → V → MvPolynomial σ K)
    (B : U → σ →₀ ℕ) :=
  ∀ n i, ∃ f : V → K, ∀ n',
    Agree k (translate (x n') (lin f (w n'))) (atom K (B i) n n')

structure Scheme (σ U : Type) (q k : ℕ) where
  pow : Fin q → σ →₀ ℕ
  rem : U → σ →₀ ℕ
  index : (σ →₀ ℕ) → ℕ
  tail : (σ →₀ ℕ) → U → Prop
  small : ∀ i j l u, (pow i + pow j + (pow l + rem u)).degree ≤ k
  count : ∀ i j l u, index (pow i + pow j + (pow l + rem u)) = i.val+j.val+l.val
  exact : ∀ i j l u v, tail (pow i + pow j + (pow l + rem u)) v ↔ v = u

namespace Scheme

variable (s : Scheme σ U q k)

def target (c : Fin q → K) (j : Fin q) (u : U) (o : Mon σ k) :=
  if s.tail o.val u then c j ^ s.index o.val else 0

def first (i : Fin q) := s.pow i

def last (i : Fin q × U) := s.pow i.1 + s.rem i.2

def weights (c : Fin q → K) (z : Fin q) (i : Fin q) : K := dual c i z

def read (c : Fin q → K) (L : N → Fin q → V → K) (T : N → Fin q × U → R → K) :
    Reader N (Fin q) U (Mon σ k) V R K where
  evalL := fun (n,j) v => ∑ i, weights c j i * L n i v
  evalP := fun (n,j) v => ∑ i, weights c j i * L n i v
  evalM := fun _ => s.target c
  evalT := fun (n,j) u r => ∑ i, weights c j i * T n (i,u) r

variable [Finite σ]

lemma score_atoms (c : Fin q → K) (j : Fin q) (u u' : U)
    (n₁ n₂ n₃ n : N) (i i' i'' : Fin q) :
    score (s.target c j u)
      (atom K (s.first i) n₁ n * atom K (s.first i') n₂ n *
        atom K (s.last (i'',u')) n₃ n) =
    if n₁ = n ∧ n₂ = n ∧ n₃ = n ∧ u = u'
      then c j ^ i.val * c j ^ i'.val * c j ^ i''.val else 0 := by
  by_cases hv : n₁ = n ∧ n₂ = n ∧ n₃ = n
  · rcases hv with ⟨rfl,rfl,rfl⟩
    simp only [atom,ite_true,first,last,monomial_mul_monomial,one_mul,score_monomial _ _ (s.small ..),
      target,s.count,s.exact, true_and,pow_add]
  · by_cases h₁ : n₁ = n <;> by_cases h₂ : n₂ = n <;> by_cases h₃ : n₃ = n <;>
      simp_all [atom,score]

lemma score_weights {c : Fin q → K} (hc : Function.Injective c) (j : Fin q) (u u' : U)
    (i h z : N × Fin q) (n : N) :
    score (s.target c j u)
      (lin (weights c i.2) (fun a => atom K (s.first a) i.1 n) *
        lin (weights c h.2) (fun a => atom K (s.first a) h.1 n) *
        lin (weights c z.2) (fun a => atom K (s.last (a,u')) z.1 n)) =
    if (i,(n,j),h,z) = diag4 (n,j) ∧ u = u' then 1 else 0 := by
  rw [score_triple]
  simp only [s.score_atoms, weights]
  by_cases e : i.1 = n ∧ h.1 = n ∧ z.1 = n ∧ u = u'
  · simp only [e,true_and,ite_true]
    have id : (∑ a, ∑ b, ∑ d, (c j ^ a.val * c j ^ b.val * c j ^ d.val) *
        (dual c a i.2 * dual c b h.2 * dual c d z.2)) =
        (∑ a, c j ^ a.val * dual c a i.2) * (∑ b, c j ^ b.val * dual c b h.2) *
          (∑ d, c j ^ d.val * dual c d z.2) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [id, dual_right hc, dual_right hc, dual_right hc]
    rcases i with ⟨i,x⟩
    rcases h with ⟨h,y⟩
    rcases z with ⟨z,v⟩
    simp only at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    simp [diag4,mul_ite,ite_and,eq_comm]
    split_ifs <;> simp_all
  · have hne : ¬ ((i,(n,j),h,z) = diag4 (n,j) ∧ u = u') := by
      rintro ⟨h',hu⟩
      simp [diag4] at h'
      obtain ⟨rfl,rfl,rfl⟩ := h'
      exact e ⟨rfl,rfl,rfl,hu⟩
    simp [e,hne]

theorem reader_exists [Fintype V] [Fintype R] {c : Fin q → K}
    (hc : Function.Injective c) {x : N → σ → K}
    {w : V → MvPolynomial σ K} {r : N → R → MvPolynomial σ K}
    (hw : Select k x (fun _ => w) s.first)
    (hr : Select k x r s.last) :
    ∃ S : Reader N (Fin q) U (Mon σ k) V R K, S.good (jetProbe k x w r) := by
  unfold Select at hw hr
  choose L hL using hw
  choose T hT using hr
  refine ⟨s.read c L T, ?_⟩
  intro n j u i h z u'
  simp only [read, jetProbe, map_mul]
  rw [score_lin]
  simp only [lin_lin, ← translate_lin]
  have h1 := Agree.lin (fun a => hL i.1 a n) (weights c i.2)
  have h2 := Agree.lin (fun a => hL h.1 a n) (weights c h.2)
  have h3 := Agree.lin (fun a => hT z.1 (a,u') n) (weights c z.2)
  simp only [← translate_lin] at h1 h2 h3
  rw [((h1.mul h2).mul h3).score, s.score_weights hc]
  split <;> simp_all only

end Scheme
end Consecutive.Label
