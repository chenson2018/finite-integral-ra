/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.ForcedNesting
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# A reduction to three complete chains in 79₈₃

The triangular arrays in the original representation give complete
cyclic tripartite graphs of every finite size. In an ultrapower the
three parts can simultaneously have any prescribed linear order.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

universe u v

variable {X : Type u} {I : Type*} (M : code.Rep X)

namespace Extension

variable (U : Ultrafilter I)

local notation "G" => Germ (U : Filter I) X

theorem existsLabel (x y : G) :
    ∃ a : Fin 5, Germ.LiftRel (fun p q ↦ M.L p q = a.val) x y := by
  induction x,y using Germ.inductionOn₂ with
  | _ f g =>
    simp only [Germ.liftRel_coe]
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun i ↦ ⟨⟨_,M.lt (f i) (g i)⟩,rfl⟩

noncomputable def label (x y : G) := (existsLabel M U x y).choose.val

theorem labels (x y : I → X) :
    ∀ᶠ i in U, M.L (x i) (y i) = label M U x y :=
  (existsLabel M U x y).choose_spec

theorem label_eq {x y : I → X} {a} (h : ∀ᶠ i in U, M.L (x i) (y i) = a) :
    label M U x y = a := by
  obtain ⟨_,l,t⟩ := ((labels M U x y).and h).exists
  exact l.symm.trans t

/-- Choose witnesses separately on the indices where the cycle holds. -/
noncomputable def rep : code.Rep G where
  L := label M U
  lt x y := (existsLabel M U x y).choose.isLt
  eq_zero_iff x y := by
    induction x,y using Germ.inductionOn₂ with
    | _ f g =>
      rw [Germ.coe_eq]
      exact ⟨fun t ↦ (labels M U f g).mono fun i e ↦
        (M.eq_zero_iff _ _).mp (e.trans t),
        fun e ↦ label_eq M U (e.mono fun i z ↦ (M.eq_zero_iff _ _).mpr z)⟩
  cyc x y z := by
    induction x,y,z using Germ.inductionOn₃ with
    | _ f g h =>
      obtain ⟨i,a,b,c⟩ := ((labels M U f h).and ((labels M U h g).and (labels M U f g))).exists
      rw [← a,← b,← c]
      exact M.cyc _ _ _
  wit x y a b ha hb ok := by
    induction x,y using Germ.inductionOn₂ with
    | _ f g =>
      obtain ⟨i,_⟩ := (labels M U f g).exists
      have : Nonempty X := ⟨f i⟩
      have ev : ∀ᶠ i in U, ∃ z, M.L (f i) z = a ∧ M.L z (g i) = b :=
        (labels M U f g).mono fun i e ↦ M.wit _ _ _ _ ha hb (by rw [e]; exact ok)
      obtain ⟨z,t⟩ := Filter.skolem.mp ev
      exact ⟨z,label_eq M U (t.mono fun _ h ↦ h.1),label_eq M U (t.mono fun _ h ↦ h.2)⟩

theorem preserves (x y : X) :
    (rep M U).L (Germ.const x) (Germ.const y) = M.L x y :=
  label_eq M U (x := fun _ ↦ x) (y := fun _ ↦ y) (Eventually.of_forall fun _ ↦ rfl)

end Extension

variable [LinearOrder I]

/-- Three copies of the order with cyclic red arrows between the copies. -/
def OrderedParts (M : code.Rep X) (x y z : I → X) :=
    (∀ i j, i < j → M.L (x i) (x j) = 3 ∧ M.L (y i) (y j) = 3 ∧ M.L (z i) (z j) = 3) ∧
    ∀ i j, M.L (x i) (y j) = 1 ∧ M.L (y i) (z j) = 1 ∧ M.L (z i) (x j) = 1

def ThreeOrders (M : code.Rep X) (I : Type*) [LinearOrder I] :=
  ∃ x y z : I → X, OrderedParts M x y z

private theorem part {x : ℕ → X} (b : BlueChain M x) (F : Finset I) (m : ℕ) :
    ∃ f : I → ℕ, (∀ i, m ≤ f i ∧ f i ≤ m + F.card) ∧
      ∀ i ∈ F, ∀ j, i < j → M.L (x (f i)) (x (f j)) = 3 := by
  let rank (i : I) := (F.filter (· < i)).card
  have le (i) : rank i ≤ F.card := Finset.card_filter_le _ _
  have inc (i) (hi : i ∈ F) (j) (lt : i < j) : rank i < rank j := by
    apply Finset.card_lt_card
    constructor
    · intro t h
      obtain ⟨a,d⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨a,d.trans lt⟩
    intro sub
    exact lt_irrefl i (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hi,lt⟩))).2
  obtain ⟨d,hd,t⟩ := b
  rcases hd with rfl|rfl
  · exact ⟨fun i ↦ m + rank i,fun i ↦ ⟨by dsimp only; omega,Nat.add_le_add_left (le i) m⟩,
      fun i hi j ij ↦ t _ _ (Nat.add_lt_add_left (inc i hi j ij) m)⟩
  refine ⟨fun i ↦ m + (F.card - rank i),fun i ↦ ⟨by dsimp only; omega,by dsimp only; omega⟩,
    fun i hi j ij ↦ ?_⟩
  have := inc i hi j ij
  have := le j
  exact flip M (.inr rfl) (t _ _ (by dsimp only; omega))

private theorem fixedTables [Nonempty X] (E : Finset X) :
    ∃ x y z : ℕ → X, (∀ i, x i ∉ E ∧ y i ∉ E ∧ z i ∉ E) ∧
      (∀ p ∈ E, ∀ i j, M.L p (x i) = M.L p (x j) ∧ M.L p (y i) = M.L p (y j) ∧
        M.L p (z i) = M.L p (z j)) ∧
      BlueChain M x ∧ BlueChain M y ∧ BlueChain M z ∧
      RedTriangleTable M x y ∧ RedTriangleTable M x z ∧ RedTriangleTable M y z := by
  obtain ⟨_,_,r,s,inf,u⟩ := forcedNesting M
  obtain ⟨x,y,z,o,bx,by',bz,xy,xz,yz⟩ := nestedTables M r s inf u E
  let lab (p q : X) : Fin 5 := ⟨M.L p q,M.lt p q⟩
  let c (i : ℕ) (p : ↥E) := (lab p (x i),lab p (y i),lab p (z i))
  obtain ⟨g,_,inc,e⟩ := thin (fun i _ ↦ c i)
  have same (i j) : c (g i) = c (g j) :=
    (e i (i+1) (by omega)).trans (e j (j+1) (by omega)).symm
  have chain {a} (h : BlueChain M a) : BlueChain M (a ∘ g) := by
    obtain ⟨d,b,t⟩ := h
    exact ⟨d,b,fun _ _ lt ↦ t _ _ (inc lt)⟩
  have table {a b} (h : RedTriangleTable M a b) :
      RedTriangleTable M (a ∘ g) (b ∘ g) := by
    obtain ⟨d,f,t,l,k,h₁,h₂⟩ := h
    exact ⟨d,f,t,l,k,fun _ _ u ↦ h₁ _ _ (inc.monotone u),fun _ _ u ↦ h₂ _ _ (inc u)⟩
  refine ⟨x ∘ g,y ∘ g,z ∘ g,fun i ↦ (o (g i)).2.2,?_,chain bx,chain by',chain bz,
    table xy,table xz,table yz⟩
  intro p m i j
  have t := congrFun (same i j) ⟨p,m⟩
  exact ⟨congrArg (fun v ↦ v.1.val) t,congrArg (fun v ↦ v.2.1.val) t,
    congrArg (fun v ↦ v.2.2.val) t⟩

/-- The same finite subsets of all three orders can be realized away
from any prescribed finite set of old points. -/
theorem finiteOrders [Nonempty X] (F : Finset I) (E : Finset X) :
    ∃ x y z : I → X, (∀ i, x i ∉ E ∧ y i ∉ E ∧ z i ∉ E) ∧
      (∀ p ∈ E, ∀ i j, M.L p (x i) = M.L p (x j) ∧ M.L p (y i) = M.L p (y j) ∧
        M.L p (z i) = M.L p (z j)) ∧
      (∀ i ∈ F, ∀ j, i < j → M.L (x i) (x j) = 3 ∧ M.L (y i) (y j) = 3 ∧ M.L (z i) (z j) = 3) ∧
      ∀ i j, M.L (x i) (y j) = 1 ∧ M.L (y i) (z j) = 1 ∧ M.L (z i) (x j) = 1 := by
  obtain ⟨x,y,z,o,same,bx,by',bz,xy,xz,yz⟩ := fixedTables M E
  obtain ⟨f,rf,cx⟩ := part M bx F 0
  obtain ⟨g,rg,cy⟩ := part M by' F F.card
  obtain ⟨h,rh,cz⟩ := part M bz F (F.card + F.card)
  have fg i j : f i ≤ g j := by have := rf i; have := rg j; omega
  have gh i j : g i ≤ h j := (rg i).2.trans (rh j).1
  have edges (i j k) :
      Red (M.L (x (f i)) (y (g j))) ∧ Red (M.L (x (f i)) (z (h k))) ∧
      Red (M.L (y (g j)) (z (h k))) :=
    ⟨xy.upper _ _ (fg i j),xz.upper _ _ ((fg i j).trans (gh j k)),yz.upper _ _ (gh j k)⟩
  have ox i := (o (f i)).1
  have oy i := (o (g i)).2.1
  have oz i := (o (h i)).2.2
  have sx p m i j := (same p m (f i) (f j)).1
  have sy p m i j := (same p m (g i) (g j)).2.1
  have sz p m i j := (same p m (h i) (h j)).2.2
  obtain ⟨a,_,ra,_,_,eq,_⟩ := xy
  rcases ra with rfl|rfl
  · refine ⟨x ∘ f,y ∘ g,z ∘ h,fun i ↦ ⟨ox i,oy i,oz i⟩,
      fun p m i j ↦ ⟨sx p m i j,sy p m i j,sz p m i j⟩,
      fun i m j t ↦ ⟨cx i m j t,cy i m j t,cz i m j t⟩,fun i j ↦ ?_⟩
    have lab i j k := redTriangle M (eq _ _ (fg i j)) (edges i j k).2.1 (edges i j k).2.2
    exact ⟨eq _ _ (fg i j),(lab i i j).1,(lab j j i).2⟩
  refine ⟨y ∘ g,x ∘ f,z ∘ h,fun i ↦ ⟨oy i,ox i,oz i⟩,
    fun p m i j ↦ ⟨sy p m i j,sx p m i j,sz p m i j⟩,
    fun i m j t ↦ ⟨cy i m j t,cx i m j t,cz i m j t⟩,fun i j ↦ ?_⟩
  have back i j : M.L (y (g j)) (x (f i)) = 1 := by
    rw [M.L_conv sound.lawful (x (f i)) (y (g j)),eq _ _ (fg i j)]
    rfl
  have lab i j k := redTriangle M (back i j) (edges i j k).2.2 (edges i j k).2.1
  exact ⟨back j i,(lab i i j).1,(lab j j i).2⟩

/-- Every old vertex sees the new chain in a single nonidentity label. -/
def UniformOver {Y : Type*} (R : code.Rep Y) (e : X → Y) (x : I → Y) :=
  ∀ p i, x i ≠ e p ∧ ∀ j, R.L (e p) (x i) = R.L (e p) (x j)

/-- Enlarge the network without changing any old label. All three parts
are fresh and uniform over the whole original network. -/
theorem extendOrders [Nonempty X] (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ ∃ x y z : I → Y, OrderedParts R x y z ∧
        UniformOver R e x ∧ UniformOver R e y ∧ UniformOver R e z := by
  classical
  let D := Finset I × Finset X
  let U := Ultrafilter.of (atTop : Filter D)
  let R := Extension.rep M U
  let e : X → Germ (U : Filter D) X := Germ.const
  have old (x y) : R.L (e x) (e y) = M.L x y := Extension.preserves M U x y
  have inj : Function.Injective e := fun x y eq ↦ (M.eq_zero_iff x y).mp
    ((old x y).symm.trans ((R.eq_zero_iff _ _).mpr eq))
  choose x y z out same order cycle using fun F : D ↦ finiteOrders M F.1 F.2
  have mem (i : I) : ∀ᶠ F in (U : Filter D), i ∈ F.1 :=
    ((eventually_ge_atTop (({i},∅) : D)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ s ↦ s.1 (Finset.mem_singleton_self i)
  have oldMem (p : X) : ∀ᶠ F in (U : Filter D), p ∈ F.2 :=
    ((eventually_ge_atTop ((∅,{p}) : D)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ s ↦ s.2 (Finset.mem_singleton_self p)
  let lift (a : D → I → X) (i : I) : Germ (U : Filter D) X := Germ.ofFun (fun F ↦ a F i)
  have uniform (a : D → I → X) (fresh : ∀ F i, a F i ∉ F.2)
      (eq : ∀ F p, p ∈ F.2 → ∀ i j, M.L p (a F i) = M.L p (a F j)) :
      UniformOver R e (lift a) := by
    intro p i
    constructor
    · intro h
      have ev : ∀ᶠ F in (U : Filter D), a F i = p :=
        (Germ.coe_eq (f := fun F ↦ a F i) (g := fun _ ↦ p) (l := (U : Filter D))).mp h
      obtain ⟨F,m,t⟩ := ((oldMem p).and ev).exists
      exact fresh _ _ (t.symm ▸ m)
    intro j
    apply Extension.label_eq M U (x := fun _ ↦ p) (y := fun F ↦ a F i)
    exact ((oldMem p).and (Extension.labels M U (fun _ ↦ p) (fun F ↦ a F j))).mono
      fun F h ↦ (eq F p h.1 i j).trans h.2
  refine ⟨_,R,e,inj,old,lift x,lift y,lift z,⟨?_,?_⟩,
    uniform _ (fun F i ↦ (out F i).1) (fun F p m i j ↦ (same F p m i j).1),
    uniform _ (fun F i ↦ (out F i).2.1) (fun F p m i j ↦ (same F p m i j).2.1),
    uniform _ (fun F i ↦ (out F i).2.2) (fun F p m i j ↦ (same F p m i j).2.2)⟩
  · intro i j h
    exact ⟨Extension.label_eq M U ((mem i).mono fun F m ↦ (order F i m j h).1),
      Extension.label_eq M U ((mem i).mono fun F m ↦ (order F i m j h).2.1),
      Extension.label_eq M U ((mem i).mono fun F m ↦ (order F i m j h).2.2)⟩
  intro i j
  exact ⟨Extension.label_eq M U (Eventually.of_forall fun F ↦ (cycle F i j).1),
    Extension.label_eq M U (Eventually.of_forall fun F ↦ (cycle F i j).2.1),
    Extension.label_eq M U (Eventually.of_forall fun F ↦ (cycle F i j).2.2)⟩

theorem representable_iff_threeOrders (I : Type) [LinearOrder I] :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y), ThreeOrders R I := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    obtain ⟨Y,R,e,_,_,x,y,z,t,_⟩ := extendOrders M I
    exact ⟨Y,⟨e (Classical.choice h)⟩,R,x,y,z,t⟩
  rintro ⟨Y,h,R,_⟩
  exact ⟨Y,h,⟨R⟩⟩

end RACatalog.S0N2.RA79
