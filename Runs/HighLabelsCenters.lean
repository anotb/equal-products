module

public import Runs.HighLabelsRank
public import Runs.ProjCertificate

/-!
# Certificate input for the entire family
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

variable {Λ : Type} {L J k l b B B' e N θ d : ℕ}
  {len : Entry (Index L J) → ℕ} {x : Λ → Col len → ℤ}
  {X : Bool → ℕ} {u : Λ → Bool → ℤ}

theorem Family.centers
    (F : Family (grid L J k l b B B' (Detect.movingLeading e k l N)) len d X u θ x)
    (S : Finset ℕ) (s : ℕ) (hd : 0 < d)
    (ht : ∀ z, eval (node X u z) (Detect.movingLeading e k l N) ≠ 0) :
    IntegerCenters k l b B B' e N len
      (group (grid L J k l b B B' (Detect.movingLeading e k l N)) x S s) x := by
  refine ⟨fun i => Or.inl ⟨i,rfl⟩, F.group_valid S s, F.hit hd ht,
    ⟨u,fun i => X i,fun j => ⟨F.shift j false,F.shift j true⟩,?_⟩⟩
  intro i j
  rw [F.coords]
  rfl

theorem Family.moving {t : MvPolynomial Bool ℤ} {K : Type} [Field K]
    {p m : ℕ} [Fact p.Prime] [CharP K p]
    (F : Family (grid L J k l b B B' t) len d X u θ x)
    (S : Finset ℕ) (s : ℕ) (hd : 0 < d)
    (ht : ∀ z, eval (node X u z) t ≠ 0)
    (hp : ∀ z, (eval (x z) (mZero len b t)).natAbs < p) :
    Detect.MovingLabels k l b B B' (axis false) (axis true) (fivePoly len)
      (Detect.liftPoly K t) (remPoly K len) (quoPoly K len)
      (witt p m K '' group (grid L J k l b B B' t) x S s) (fun z => witt p m K (x z)) := by
  refine movingLabels (fun z => Or.inl ⟨z,rfl⟩) (F.group_valid S s) (F.hit hd ht)
    hp u (fun i => X i) (fun z => ⟨F.shift z false,F.shift z true⟩) ?_
  intro i j
  rw [F.coords]
  rfl

end Consecutive.HighLabels
