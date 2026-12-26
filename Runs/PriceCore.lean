module

public import Runs.PricePlacement
public import OAI.NumberTheory.ABC.Cost.FocusResult
public import OAI.NumberTheory.ABC.Cost.UpperBasic

/-! Reindex the stack so that the row is last, as required by OpenAI's
activation theorem. The tensor layout and its prices do not change. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

namespace Placement

abbrev Core (I C A D V B : Type) := Space I C (A × D × V × V × B)

def core (p : Placement) (I C A D V B : Type) : Layout Plane (Core I C A D V B) :=
  scene I C p.M ((Layout.atom p.A A).prod ((Layout.atom p.L D).prod ((Layout.atom p.L V).prod
    ((Layout.atom p.P V).prod (Layout.atom p.T B)))))

def packed (p : Placement) (I C A D V B R : Type) : Layout Plane (Core I C A D V B × R) :=
  (p.core I C A D V B).prod (.atom p.T R)

variable {I C A D V B R F W K : Type}

def split : Raw I C A D V B R ≃ Core I C A D V B × R where
  toFun := fun (tag,c,x,r) => ((tag,c,x),r)
  invFun := fun ((tag,c,x),r) => (tag,c,x,r)
  left_inv _ := rfl
  right_inv _ := rfl

def pack (Z : Raw I C A D V B R → K) : Core I C A D V B × R → K := Z ∘ split.symm

theorem split_local (p : Placement) :
    (p.raw I C A D V B R).Local (p.packed I C A D V B R) split :=
  fun _ _ _ h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

theorem packed_supp (p : Placement) (I C A D V B R : Type) :
    (p.packed I C A D V B R).supp ⊆ p.sites := by
  unfold packed core scene
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp [sites]

/-- Apply the two kernels retaining the two evaluation registers.
Here W is the testing wire and F is the packet. -/
def runTest [CommSemiring K] [Fintype W] [Fintype R]
    (f : Core I C A D V B × R → F → W → K)
    (g : Core I C A D V B × R → F → W → R → K)
    (Z : Raw I C A D V B R → K) : Output I C A D V B R F → K :=
  fun j => act f g (pack Z) (split j.1,j.2)

theorem runTest_apply [CommSemiring K] [Fintype W] [Fintype R]
    (f : Core I C A D V B × R → F → W → K)
    (g : Core I C A D V B × R → F → W → R → K)
    (Z : Raw I C A D V B R → K) (tag : Tag I) (c : C) (x : A × D × V × V × B) (r : R)
    (u v : F) :
    runTest f g Z ((tag,c,x,r),u,v) =
      ∑ w, ∑ h, g ((tag,c,x),r) v w h * (f ((tag,c,x),r) u w * Z (tag,c,x,h)) := rfl

def inlet (f : A → F → W → K) (z : Core I C A D V B × R) := f z.1.2.2.1

def outlet (g : B → R → F → W → R → K) (z : Core I C A D V B × R) :=
  g z.1.2.2.2.2.2.2 z.2

theorem inlet_at (p : Placement) (f : A → F → W → K) :
    (p.packed I C A D V B R).At p.A (inlet f) :=
  fun _ _ h => congrArg f (h.1.2.2.1 rfl)

theorem outlet_at (p : Placement) (g : B → R → F → W → R → K) :
    (p.packed I C A D V B R).At p.T (outlet g) :=
  fun _ _ h => congrArg₂ g (h.1.2.2.2.2.2.2 rfl) (h.2 rfl)

variable [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B] [Finite R]

theorem pack_val [Field K] (H : ColdPrice K) (p : Placement)
    (Z : Raw I C A D V B R → K) :
    H.val (p.packed I C A D V B R) (pack Z) = H.val (p.raw I C A D V B R) Z :=
  H.val_equiv split.symm (p.split_local.symm) (fun _ => rfl)

omit [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B] [Finite R] in
def split_wave (n : ℕ) :
    Fin n × (Fin n → Raw I C A D V B R) ≃ Fin n × (Fin n → Core I C A D V B × R) where
  toFun := fun (k,x) => (k, split ∘ x)
  invFun := fun (k,x) => (k, split.symm ∘ x)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pack_marked [Field K] (H : ColdPrice K) (p : Placement)
    (U Z : Raw I C A D V B R → K) (n : ℕ) :
    H.val (wave (p.packed I C A D V B R) p.M n) (markedTensor n (pack U) (pack Z)) =
    H.val (wave (p.raw I C A D V B R) p.M n) (markedTensor n U Z) := by
  apply Eq.symm
  refine H.val_equiv (split_wave n) ?_ ?_
  · exact fun a _ _ h => ⟨h.1, fun i => p.split_local a (h.2 i)⟩
  · rintro ⟨k,x⟩
    change markedTensor n U Z (k,x) = markedTensor n (pack U) (pack Z) (k,split ∘ x)
    rw [markedTensor_eq_mul_prod_erase, markedTensor_eq_mul_prod_erase]
    rfl

variable [Field K] {P : UpperPrice K} {p : Placement} {a : ℝ}

theorem pack_cheap {Z : Raw I C A D V B R → K}
    (h : P.Cheap (p.raw I C A D V B R) Z a) :
    P.Cheap (p.packed I C A D V B R) (pack Z) a := h.pull (p.split_local.symm)

theorem cheap_output [Finite F] {Z : Output I C A D V B R F → K}
    (h : P.Cheap (p.output I C A D V B R F) Z a) :
    P.Cheap ((p.packed I C A D V B R).prod (.wire p.A p.T F))
      (fun j => Z (split.symm j.1,j.2)) a :=
  h.pull (fun site _ _ hs => ⟨p.split_local.symm site hs.1, hs.2⟩)

theorem unpack_output [Finite F] {Z : (Core I C A D V B × R) × F × F → K}
    (h : P.Cheap ((p.packed I C A D V B R).prod (.wire p.A p.T F)) Z a) :
    P.Cheap (p.output I C A D V B R F) (fun j => Z (split j.1,j.2)) a :=
  h.pull (fun site _ _ hs => ⟨p.split_local site hs.1, hs.2⟩)

section

variable [Fintype W] [Fintype R] [Finite F]

theorem has_test {U Z : Raw I C A D V B R → K}
    {f : Core I C A D V B × R → F → W → K}
    {g : Core I C A D V B × R → F → W → R → K}
    (hf : (p.packed I C A D V B R).At p.A f)
    (hg : (p.packed I C A D V B R).At p.T g)
    (hu : P.Cheap (p.output I C A D V B R F) (runTest f g U) a)
    (hz : P.Cheap (p.output I C A D V B R F) (runTest f g Z - tmul Z (wire F K)) a) :
    HasTest P p.A p.T F W (p.packed I C A D V B R) (pack U) (pack Z) a :=
  ⟨f, g, hf, hg, cheap_output hu, cheap_output hz⟩

end

end Placement

end Consecutive.Price
