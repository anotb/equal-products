module

public import Runs.LabelSupply

/-! Reading the shared interpolation index from the two evaluation legs,
the probe row and its derivative order. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)


variable {N O V R D A B I K J U : Type} [Field K]

/-- Four local linear maps. The transport registers are unaffected. -/
structure Reader (N J U O V R K : Type) where
  evalL : N × J → V → K
  evalP : N × J → V → K
  evalT : N × J → U → R → K
  evalM : N → J → U → O → K

def Reader.good [Fintype O] [Fintype V] [Fintype R]
    (S : Reader N J U O V R K) (z : Probe N O V R K) :=
  ∀ n j u i k h u',
    (∑ o, ∑ v, ∑ w, ∑ r, z n o v w r *
      (S.evalM n j u o * S.evalL i v * S.evalP k w * S.evalT h u' r)) =
    if (i,(n,j),k,h) = diag4 (n,j) ∧ u = u' then 1 else 0

abbrev Decoded (N J A D B U : Type) :=
  ((N × J) × (N × J) × (N × J) × (N × J)) ×
      StackBound.Shape A D D B Unit × (U × U)

def readLayout (a l m p t : Plane) (N J A D B U : Type) :
    Layout Plane (Decoded N J A D B U) :=
  (four l m p t (N × J)).prod
    ((StackBound.layout a l m t A D D B Unit).prod (Layout.wire m t U))

def part (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (U : Type) (j : N × J) : Decoded N J A D B U → K :=
  tmul (fun y => if y = diag4 j then 1 else 0)
    (tmul (carrier mask out (e j.1)) (wire U K))

lemma read_supp (a l m p t : Plane) :
    (readLayout a l m p t N J A D B U).supp ⊆ ({a,l,m,p,t} : Finset Plane) := by
  unfold readLayout four StackBound.layout Layout.wire
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

lemma read_blocks (a l m p t : Plane) (mask : D → A) (out : D → B) (e : N → Matrix D D K) :
    IsBlock {l,m,p,t} (readLayout a l m p t N J A D B U) (part mask out e U) := by
  intro s hs i j x y h hx hy
  have hx' : x.1 = diag4 i := by
    by_contra h'
    exact hx (by simp [part,h'])
  have hy' : y.1 = diag4 j := by
    by_contra h'
    exact hy (by simp [part,h'])
  have h' := h.1
  rw [hx',hy'] at h'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h₀|h₀|h₀|h₀
  · exact h'.1 h₀
  · exact h'.2.1 h₀
  · exact h'.2.2.1 h₀
  · exact h'.2.2.2 h₀

variable [Fintype N] [Fintype J]

lemma read_value (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (n : N) (j : J) (i k h : N × J) (u u' : U)
    (w : StackBound.Shape A D D B Unit) :
    (∑ q, part mask out e U q) ((i,(n,j),k,h),w,u,u') =
      carrier mask out (e n) w *
      (if (i,(n,j),k,h) = diag4 (n,j) ∧ u = u' then 1 else 0) := by
  rw [Finset.sum_apply, Finset.sum_eq_single (n,j)]
  · unfold part
    simp only [tmul_apply, wire]
    by_cases h₁ : (i,(n,j),k,h) = diag4 (n,j) <;> by_cases h₂ : u = u' <;> simp [h₁,h₂]
  · intro q _ hq
    have h' : (i,(n,j),k,h) ≠ diag4 q := fun he =>
      hq (congrArg (fun u => u.2.1) he).symm
    simp [part,h']
  · simp

variable [Finite A] [Finite B] [Fintype D] [Fintype O] [Fintype R]
  [Fintype V] [Finite U] [Finite I]

/-- Extract one selected group and simultaneously apply the four local maps. -/
lemma read_price (H : PlanePrice (trivAV K)) (a l m p t : Plane)
    {S : Reader N J U O V R K} {z : Probe N O V R K} (hs : S.good z)
    (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (Y : Price.Space I (Col N D O) (Leg A D V B R) → K)
    (tag : Price.Tag I) (hY : ∀ x, Y (tag,x) = group mask out e z x) :
    H.val (readLayout a l m p t N J A D B U)
      (∑ q, part mask out e U q) ≤ H.val (shape a l m p t I N D O A V B R) Y := by
  let aux := (Layout.atom m O).prod ((Layout.atom l V).prod
    ((Layout.atom p V).prod (.atom t R)))
  refine H.val_le_of_pull_contract aux
    (fun (((_,(n,_),_,_),((a',x,y,b),_),_),o,v,w,r) => (tag,(n,y,o),(a',x,v,w,b),r))
    (fun (((i,(n,j),k,h),_,u,u'),o,v,w,r) =>
      S.evalM n j u o * S.evalL i v * S.evalP k w * S.evalT h u' r)
    ?_ ?_ (fun _ => trivAV_le_one _) ?_
  · rintro s x y ⟨⟨⟨-,hn,-,-⟩,⟨⟨ha,hx,hy,hb⟩,-⟩,-⟩,ho,hv,hw,hr⟩
    exact ⟨fun _ => rfl, fun h => congrArg₂ (fun (i : N × J) (z : D × O) =>
       (i.1,z)) (hn h) (congrArg₂ Prod.mk (hy h) (ho h)), ⟨ha,hx,hv,hw,hb⟩,hr⟩
  · refine Layout.Pure.mul (Layout.Pure.mul (Layout.Pure.mul
      (Layout.At.pure (s := m) ?_) (Layout.At.pure (s := l) ?_))
      (Layout.At.pure (s := p) ?_)) (Layout.At.pure (s := t) ?_)
    · intro x y e
      exact congrArg₂ (fun (i : N × J) (u : U × O) => S.evalM i.1 i.2 u.1 u.2)
        (e.1.1.2.1 rfl) (congrArg₂ Prod.mk (e.1.2.2.1 rfl) (e.2.1 rfl))
    · intro x y e
      exact congrArg₂ S.evalL (e.1.1.1 rfl) (e.2.2.1 rfl)
    · intro x y e
      exact congrArg₂ S.evalP (e.1.1.2.2.1 rfl) (e.2.2.2.1 rfl)
    · intro x y e
      exact congrArg₂ (fun (h : N × J) (u : U × R) => S.evalT h u.1 u.2) (e.1.1.2.2.2 rfl)
        (congrArg₂ Prod.mk (e.1.2.2.2 rfl) (e.2.2.2.2 rfl))
  · rintro ⟨⟨i,⟨n,j⟩,k,h⟩,⟨⟨a',x,y,b⟩,_⟩,u,u'⟩
    rw [read_value, ← hs n j u i k h u']
    simp only [Fintype.sum_prod_type, hY, group, carrier]
    split
    · simp only [Finset.mul_sum, mul_assoc]
    · simp

variable [Nonempty J] [Nonempty N] [Nonempty U]

lemma lower_read (H : PlanePrice (trivAV K)) {a l m p t : Plane}
    (bonus : Bonus {a,l,m,p,t} {l,m,p,t})
    {S : Reader N J U O V R K} {z : Probe N O V R K} (hs : S.good z)
    (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (Y : Price.Space I (Col N D O) (Leg A D V B R) → K)
    (tag : Price.Tag I) (hY : ∀ x, Y (tag,x) = group mask out e z x)
    {loss : ℝ}
    (bound : ∀ i, ↑(StackBound.fee a l m t A D B - loss) ≤
      H.val (StackBound.layout a l m t A D D B Unit) (carrier mask out (e i))) :
    (↑(reference a l m p t A D B (N × J) U - loss) : WithBot ℝ) ≤
      H.val (shape a l m p t I N D O A V B R) Y := by
  refine le_trans ?_ (read_price H a l m p t hs mask out e Y tag hY)
  rw [reference, add_sub_right_comm, add_sub_right_comm
    (StackBound.fee ..), Nat.card_eq_fintype_card (α := N × J)]
  refine bonus H (read_supp ..) (read_blocks a l m p t mask out e) ?_
  intro i
  unfold readLayout part
  rw [H.val_tmul, H.val_delta, zero_add, H.val_tmul, H.val_wire,
      Flat.Cap.width_pair, WithBot.coe_add]
  exact add_le_add (bound i.1) le_rfl

lemma lower_selected [Nonempty A] [Nonempty B] [Nonempty D]
    (H : PlanePrice (trivAV K)) {a l m p t l' m' l₀ m₀ : Plane}
    (bonus : Bonus {a,l,m,p,t} {l,m,p,t})
    (mirror : StackBound.Mirror a l m t l' m' l₀ m₀)
    {S : Reader N J U O V R K} {z : Probe N O V R K} (hs : S.good z)
    (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (hm : StackBound.Balanced mask) (ho : StackBound.Balanced out)
    (he : ∀ i, StackBound.HasLeftInv (e i))
    (Y : Price.Space I (Col N D O) (Leg A D V B R) → K)
    (tag : Price.Tag I) (hY : ∀ x, Y (tag,x) = group mask out e z x) :
    (↑(reference a l m p t A D B (N × J) U -
      2 * (StackBound.fee a l m t A D B - StackBound.fee a l₀ m₀ t A D B)) : WithBot ℝ) ≤
      H.val (shape a l m p t I N D O A V B R) Y :=
  lower_read H bonus hs mask out e Y tag hY
    (fun i => carrier_lower H mirror hm ho (he i))

end Consecutive.Label
