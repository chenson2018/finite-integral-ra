/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ForcedHalfGraph
public import Solution.Theory.RA79.ChainExtension
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Prescribing the index order of the forced half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Filter Deletion
universe u v
variable {X : Type u} {I : Type v} [LinearOrder I] {M : code.Rep X}

/-- Each chain has its own blue direction. The two cross labels
are constant on the two sides of the diagonal. -/
structure OrderedHalfGraph (M : code.Rep X) (x y : I → X) (a b c d : ℕ) : Prop where
  red : Red a
  blue : Blue b
  first : Blue c
  second : Blue d
  chains : ∀ i j, i < j → M.L (x i) (x j) = c ∧ M.L (y i) (y j) = d
  early : ∀ i j, i ≤ j → M.L (x i) (y j) = a
  late : ∀ i j, j < i → M.L (x i) (y j) = b

private theorem sameOnFinite (x y : ℕ → X) (E : Finset X) (M : code.Rep X) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ p ∈ E, ∀ i j,
      M.L p (x (g i)) = M.L p (x (g j)) ∧ M.L p (y (g i)) = M.L p (y (g j)) := by
  let lab (p q : X) : Fin 5 := ⟨M.L p q,M.lt p q⟩
  let f (i : ℕ) (p : ↥E) := (lab p (x i),lab p (y i))
  obtain ⟨g,_,inc,h⟩ := thin (fun i _ ↦ f i)
  refine ⟨g,inc,fun p m i j ↦ ?_⟩
  have eq : f (g i) = f (g j) :=
    (h i (i+1) (by omega)).trans (h j (j+1) (by omega)).symm
  have t := congrFun eq ⟨p,m⟩
  exact ⟨congrArg (fun z ↦ z.1.val) t,congrArg (fun z ↦ z.2.val) t⟩

private theorem freshChain {x : ℕ → X} (c : BlueChain M x) {g : ℕ → ℕ} (inc : StrictMono g)
    {p : X} (h : ∀ i j, M.L p (x (g i)) = M.L p (x (g j))) (i : ℕ) : x (g i) ≠ p := by
  rintro rfl
  obtain ⟨a,b,t⟩ := c
  have eq := h i (i+1)
  rw [M.L_self,t _ _ (inc (by omega))] at eq
  omega

/-- Each side of a forced half-graph in the original representation
can be thinned uniformly over a finite set. The same thinning works
for the other side and preserves both cross labels. -/
theorem HalfGraph.uniform {x y : ℕ → X} {a b : ℕ} (h : HalfGraph M x y a b)
    (E : Finset X) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ HalfGraph M (x ∘ g) (y ∘ g) a b ∧
      (∀ i, x (g i) ∉ E ∧ y (g i) ∉ E) ∧ ∀ p ∈ E, ∀ i j,
        M.L p (x (g i)) = M.L p (x (g j)) ∧ M.L p (y (g i)) = M.L p (y (g j)) := by
  obtain ⟨g,inc,t⟩ := sameOnFinite x y E M
  have sub {z} (c : BlueChain M z) : BlueChain M (z ∘ g) := by
    obtain ⟨d,k,e⟩ := c
    exact ⟨d,k,fun _ _ lt ↦ e _ _ (inc lt)⟩
  refine ⟨g,inc,⟨sub h.left,sub h.right,h.red,h.blue,fun _ _ u ↦ h.early _ _ (inc.monotone u),
    fun _ _ u ↦ h.late _ _ (inc u)⟩,fun i ↦ ⟨fun m ↦ ?_,fun m ↦ ?_⟩,t⟩
  · exact freshChain h.left inc (fun j k ↦ (t _ m j k).1) i rfl
  exact freshChain h.right inc (fun j k ↦ (t _ m j k).2) i rfl

/-- Preserve the four specified labels when changing the index order.
Both chains are uniform over the old representation, and each diagonal
preserves the predicate on its two labels to any old point. -/
theorem OrderedHalfGraph.extendWith {x y : ℕ → X} {a b c d : ℕ}
    (o : OrderedHalfGraph M x y a b c d)
    (P : X → ℕ → ℕ → Prop) (keep : ∀ p i, P p (M.L (x i) p) (M.L (y i) p))
    (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ ∃ (x y : I → Y),
        OrderedHalfGraph R x y a b c d ∧ UniformOver R e x ∧ UniformOver R e y ∧
        ∀ p i, P p (R.L (x i) (e p)) (R.L (y i) (e p)) := by
  classical
  have k := o.first
  have l := o.second
  have u := fun i j t ↦ (o.chains i j t).1
  have v := fun i j t ↦ (o.chains i j t).2
  have h : HalfGraph M x y a b :=
    ⟨⟨c,k,u⟩,⟨d,l,v⟩,o.red,o.blue,o.early,o.late⟩
  choose g inc _ out same using h.uniform
  let D := Finset I × Finset X
  let U := Ultrafilter.of (atTop : Filter D)
  let R := Extension.rep M U
  let e : X → Germ (U : Filter D) X := Germ.const
  have old (x y) : R.L (e x) (e y) = M.L x y := Extension.preserves M U x y
  have inj : Function.Injective e := fun x y eq ↦ (M.eq_zero_iff x y).mp
    ((old x y).symm.trans ((R.eq_zero_iff _ _).mpr eq))
  let rank (F : D) (i : I) := (F.1.filter (· < i)).card
  let pos (F : D) (i : I) := g F.2 (rank F i)
  let lift (z : ℕ → X) (i : I) : Germ (U : Filter D) X := Germ.ofFun (fun F ↦ z (pos F i))
  have lt {i j : I} (ij : i < j) : ∀ᶠ F in (U : Filter D), pos F i < pos F j := by
    have mem := (eventually_ge_atTop (({i},∅) : D)).filter_mono
      (Ultrafilter.of_le (atTop : Filter D))
    filter_upwards [mem] with F m
    apply inc
    apply Finset.card_lt_card
    constructor
    · intro t ht
      obtain ⟨a,b⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨a,b.trans ij⟩
    intro sub
    exact lt_irrefl i (Finset.mem_filter.mp (sub
      (Finset.mem_filter.mpr ⟨m.1 (Finset.mem_singleton_self i),ij⟩))).2
  have uniform (z : ℕ → X) (fresh : ∀ E i, z (g E i) ∉ E)
      (eq : ∀ E p, p ∈ E → ∀ i j, M.L p (z (g E i)) = M.L p (z (g E j))) :
      UniformOver R e (lift z) := by
    intro p i
    have mem : ∀ᶠ F in (U : Filter D), p ∈ F.2 :=
      ((eventually_ge_atTop ((∅,{p}) : D)).filter_mono (Ultrafilter.of_le (atTop : Filter D))).mono
        fun _ m ↦ m.2 (Finset.mem_singleton_self p)
    constructor
    · intro w
      have ev : ∀ᶠ F in (U : Filter D), z (pos F i) = p :=
        (Germ.coe_eq (f := fun F ↦ z (pos F i)) (g := fun _ ↦ p) (l := (U : Filter D))).mp w
      obtain ⟨F,m,t⟩ := (mem.and ev).exists
      exact fresh F.2 (rank F i) (t.symm ▸ m)
    intro j
    apply Extension.label_eq M U (x := fun _ ↦ p) (y := fun F ↦ z (pos F i))
    exact (mem.and (Extension.labels M U (fun _ ↦ p) (fun F ↦ z (pos F j)))).mono
      fun F h ↦ (eq F.2 p h.1 _ _).trans h.2
  refine ⟨_,R,e,inj,old,lift x,lift y,⟨h.red,h.blue,k,l,?_,?_,?_⟩,
    uniform _ (fun E i ↦ (out E i).1) (fun E p m i j ↦ (same E p m i j).1),
    uniform _ (fun E i ↦ (out E i).2) (fun E p m i j ↦ (same E p m i j).2),?_⟩
  · intro i j ij
    exact ⟨Extension.label_eq M U ((lt ij).mono fun F t ↦ u _ _ t),
      Extension.label_eq M U ((lt ij).mono fun F t ↦ v _ _ t)⟩
  · intro i j ij
    have le : ∀ᶠ F in (U : Filter D), pos F i ≤ pos F j := by
      rcases ij.eq_or_lt with rfl|t
      · exact Eventually.of_forall fun _ ↦ le_rfl
      exact (lt t).mono fun _ s ↦ s.le
    exact Extension.label_eq M U (le.mono fun _ t ↦ h.early _ _ t)
  · exact fun _ _ ij ↦ Extension.label_eq M U ((lt ij).mono fun _ t ↦ h.late _ _ t)
  intro p i
  obtain ⟨F,hx,hy⟩ := ((Extension.labels M U (fun F ↦ x (pos F i)) (fun _ ↦ p)).and
    (Extension.labels M U (fun F ↦ y (pos F i)) (fun _ ↦ p))).exists
  exact (congrArg₂ (P p) hx hy).mp (keep p (pos F i))

theorem OrderedHalfGraph.extend {x y : ℕ → X} {a b c d : ℕ}
    (o : OrderedHalfGraph M x y a b c d) (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ ∃ (x y : I → Y),
        OrderedHalfGraph R x y a b c d ∧ UniformOver R e x ∧ UniformOver R e y := by
  obtain ⟨Y,R,e,inj,old,x',y',g,r,w,_⟩ :=
    o.extendWith (fun _ _ _ ↦ True) (fun _ _ ↦ trivial) I
  exact ⟨Y,R,e,inj,old,x',y',g,r,w⟩

/-- Extend any representation, preserving all old labels, by a half-graph
of prescribed order. Each old point sees one constant label on each side. -/
theorem extendHalfGraph [Nonempty X] (M : code.Rep X) (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ ∃ (x y : I → Y) (a b c d : ℕ),
        OrderedHalfGraph R x y a b c d ∧ UniformOver R e x ∧ UniformOver R e y := by
  classical
  obtain ⟨x,y,a,b,h⟩ := forcedHalfGraph M
  obtain ⟨c,k,u⟩ := h.left
  obtain ⟨d,l,v⟩ := h.right
  have o : OrderedHalfGraph M x y a b c d :=
    ⟨h.red,h.blue,k,l,fun i j t ↦ ⟨u i j t,v i j t⟩,h.early,h.late⟩
  obtain ⟨Y,R,e,inj,old,x',y',n⟩ := o.extend I
  exact ⟨Y,R,e,inj,old,x',y',a,b,c,d,n⟩

theorem representable_iff_orderedHalfGraph (I : Type) [LinearOrder I] :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y) (x y : I → Y) (a b c d : ℕ),
        OrderedHalfGraph R x y a b c d := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    obtain ⟨Y,R,e,_,_,x,y,a,b,c,d,t,_⟩ := extendHalfGraph M I
    exact ⟨Y,⟨e (Classical.choice h)⟩,R,x,y,a,b,c,d,t⟩
  rintro ⟨Y,h,R,_⟩
  exact ⟨Y,h,⟨R⟩⟩

end RACatalog.S0N2.RA79
