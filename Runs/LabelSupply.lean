module

public import Runs.LabelTensor

/-! A single shared index on four sites supplies both evaluation vectors.
The remaining homogeneous polynomials are carried on a separate wire. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)


variable {N O V R D A B I K J U : Type}

def four {S : Type} (l m p t : S) (J : Type) : Layout S (J × J × J × J) :=
  (Layout.atom l J).prod ((Layout.atom m J).prod ((Layout.atom p J).prod (.atom t J)))

def diag4 (j : J) : J × J × J × J := (j,j,j,j)

def ghz (K J : Type) [AddCommMonoid K] [One K] [Fintype J] : J × J × J × J → K :=
  ∑ j, fun x => if x = diag4 j then 1 else 0

variable [Field K]

lemma four_support (l m p t : Plane) :
    (four l m p t J).supp ⊆ ({l,m,p,t} : Finset Plane) := by
  unfold four
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

lemma cost_ghz (H : PlanePrice (trivAV K)) (l m p t : Plane)
    (J : Type) [Fintype J] [Nonempty J] :
    H.val (four l m p t J) (ghz K J) =
      ↑(Flat.width {l,m,p,t} * log (Nat.card J)) := by
  unfold ghz
  rw [H.val_label_soft (s := {l,m,p,t}) (by simp) (four_support ..),
      soft_const, zero_add, Nat.card_eq_fintype_card]
  intro a ha i j hij
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with e | e | e | e
  · exact hij.1 e
  · exact hij.2.1 e
  · exact hij.2.2.1 e
  · exact hij.2.2.2 e

lemma sum_ghz [Fintype J] (g : J × J × J × J → K) :
    ∑ x, ghz K J x * g x = ∑ j, g (diag4 j) := by
  simp only [ghz, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

/-- The same interpolation nodes and coefficient vectors work for all groups. -/
structure Supply (J U V R K : Type) where
  left : J → V → K
  right : J → V → K
  rows : J → U → R → K

def Supply.eval [Fintype J] [Fintype U] (W : Supply J U V R K) (c : J → U → K)
    (v w : V) (r : R) : K :=
  ∑ j, ∑ u, c j u * W.left j v * W.right j w * W.rows j u r

def Supply.spans [Fintype J] [Fintype U] (W : Supply J U V R K) (z : Probe N O V R K) :=
  ∀ i o, ∃ c, ∀ v w r, z i o v w r = W.eval c v w r

variable [Fintype J] [Nonempty J] [Fintype U] [Nonempty U]
  [Finite A] [Nonempty A] [Finite D] [Nonempty D] [Finite B] [Nonempty B]
  [Finite I] [Finite N] [Finite O] [Finite V] [Finite R]

lemma upper_net (H : PlanePrice (trivAV K)) (a l m p t : Plane)
    (W : Supply J U V R K) (mask : D → A)
    (z : Price.Space I (Col N D O) (Leg A D V B R) → K)
    (c : Price.Tag I → Col N D O → D → B → J → U → K)
    (hz : ∀ i q a' x v w b r, z (i,q,(a',x,v,w,b),r) =
        if a' = mask x then W.eval (c i q x b) v w r else 0) :
    H.val (shape a l m p t I N D O A V B R) z ≤
      ↑(reference a l m p t A D B J U) := by
  let T₀ := Price.Tag I × Col N D O × J
  let h : StackBound.Shape A D T₀ B U → K :=
    fun ((a',x,(i,q,j),b),u) => if a' = mask x then c i q x b j u else 0
  have hc : StackBound.Copied h mask := by
    rintro a' x ⟨i,q,j⟩ b u
    simp [h]; tauto
  have up := (StackBound.stackBound H a l m t _ _ hc).1
  rw [reference, WithBot.coe_add, ← cost_ghz H]
  refine le_trans ?_ (add_le_add_left up _)
  rw [← H.val_tmul]
  refine H.val_le_of_pull_contract ((four l m p t J).prod (.atom t U))
    (fun ((i,q,(a',x,_,_,b),_),j,u) => (((a',x,(i,q,j.2.1),b),u),j))
    (fun ((_,_,(_,_,v,w,_),r),j,u) =>
       W.left j.1 v * W.right j.2.2.1 w * W.rows j.2.2.2 u r)
    ?_ ?_ (fun _ => trivAV_le_one _) ?_
  · rintro s y y' ⟨⟨hi,hq,⟨ha,hx,-,-,hb⟩,_⟩,hj,hu⟩
    exact ⟨⟨⟨ha,hx,fun e => Prod.ext (hi e) (Prod.ext (hq e) (hj.2.1 e)),hb⟩,hu⟩,hj⟩
  · refine Layout.Pure.mul (Layout.Pure.mul
      (Layout.At.pure (s := l) ?_) (Layout.At.pure (s := p) ?_))
      (Layout.At.pure (s := t) ?_)
    · intro y y' e
      exact congrArg₂ W.left (e.2.1.1 rfl) (e.1.2.2.1.2.2.1 rfl)
    · intro y y' e
      exact congrArg₂ W.right (e.2.1.2.2.1 rfl) (e.1.2.2.1.2.2.2.1 rfl)
    · intro y y' e
      exact congrArg₂ (fun g : R → K => g)
        (congrArg₂ W.rows (e.2.1.2.2.2 rfl) (e.2.2 rfl)) (e.1.2.2.2 rfl)
  · rintro ⟨i,q,⟨a',x,v,w,b⟩,r⟩
    rw [hz, Fintype.sum_prod_type]
    by_cases hax : a' = mask x
    · simp only [tmul_apply, h, hax, ite_true, Supply.eval]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (_ × _ × _ × _)))]
      apply Finset.sum_congr rfl
      intro u _
      refine Eq.trans ?_ ((sum_ghz (fun j => c i q x b j.2.1 u *
        (W.left j.1 v * W.right j.2.2.1 w * W.rows j.2.2.2 u r))).symm.trans ?_)
      · simp [diag4, mul_assoc]
      · apply Finset.sum_congr rfl; intros; ring
    · simp [tmul_apply, h, hax]

omit [Nonempty J] [Nonempty U] [Finite V] [Finite R] in
lemma Supply.eval_scale (W : Supply J U V R K) (d : K) (c : J → U → K)
    (v w : V) (r : R) :
    W.eval (fun j u => d * c j u) v w r = d * W.eval c v w r := by
  simp [Supply.eval, Finset.mul_sum, mul_assoc]

omit [Nonempty J] [Nonempty U] [Finite N] [Finite O] [Finite V] [Finite R] in
lemma Supply.zero (W : Supply J U V R K) : W.spans (0 : Probe N O V R K) :=
  fun _ _ => ⟨0, fun _ _ _ => by simp [Supply.eval]⟩

lemma upper_family (H : PlanePrice (trivAV K)) (a l m p t : Plane)
    (W : Supply J U V R K) (mask : D → A) (out : D → B)
    (e : Price.Tag I → N → Matrix D D K) (z : Price.Tag I → Probe N O V R K)
    (hz : ∀ i, W.spans (z i)) :
    H.val (shape a l m p t I N D O A V B R)
      (fun x => group mask out (e x.1) (z x.1) x.2) ≤
      ↑(reference a l m p t A D B J U) := by
  unfold Supply.spans at hz
  choose c hc using hz
  apply upper_net H a l m p t W mask _
    (fun i (n,y,o) x b j u => (if b = out y then e i n y x else 0) * c i n o j u)
  rintro i ⟨n,y,o⟩ a' x v w b r
  simp only [group, W.eval_scale, hc]
  by_cases ha : a' = mask x <;> by_cases hb : b = out y <;> simp [ha,hb]

lemma upper_stack [DecidableEq I] (H : PlanePrice (trivAV K)) (a l m p t : Plane)
    (W : Supply J U V R K) (mask : D → A) (out : D → B)
    (e : I → N → Matrix D D K) (z : I → Probe N O V R K)
    (e₀ : N → Matrix D D K) (z₀ : Probe N O V R K)
    (S : Finset I) (hz : ∀ i ∈ S, W.spans (z i)) (hz₀ : W.spans z₀) :
    H.val (shape a l m p t I N D O A V B R)
      (Price.stack (fun i => group mask out (e i) (z i)) S (group mask out e₀ z₀)) ≤
      ↑(reference a l m p t A D B J U) := by
  let E : Price.Tag I → N → Matrix D D K
    | some (some i) => e i
    | _ => e₀
  let Z : Price.Tag I → Probe N O V R K
    | some (some i) => if i ∈ S then z i else 0
    | some none => z₀
    | none => 0
  have hZ : ∀ i, W.spans (Z i) := by
    rintro (_ | (_ | i))
    · exact W.zero
    · exact hz₀
    · simp only [Z]; split
      · exact hz i ‹_›
      · exact W.zero
  refine le_trans (le_of_eq (congrArg (H.val _) ?_))
    (upper_family H a l m p t W mask out E Z hZ)
  funext x
  rcases x with ⟨_ | (_ | i),⟨n,y,o⟩,⟨a',d,v,w,b⟩,r⟩
  · simp [Price.stack, E, Z, group]
  · rfl
  · by_cases hi : i ∈ S <;> simp [Price.stack, E, Z, group, hi]
end Consecutive.Label
