/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ForcedRoot

/-! # Finite rooted half-graphs in the original base and arbitrary orders in an extension -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion
universe u v
variable {X : Type u} {I : Type v} [LinearOrder I] {M : code.Rep X}

/-- Each red cross edge completes a directed red triangle at the same root. -/
structure OrderedRoot (M : code.Rep X) (p : X) (x y : I → X) (a b c d : ℕ) : Prop
    extends OrderedHalfGraph M x y a b c d where
  anchor : ∀ i, M.L p (x i) = a ∧ M.L (y i) p = a

theorem AnchoredHalf.ordered (h : AnchoredHalf M) :
    ∃ (p : X) (x y : ℕ → X) (a b c d : ℕ), OrderedRoot M p x y a b c d := by
  obtain ⟨p,x,y,a,b,o,t⟩ := h
  obtain ⟨c,k,r⟩ := o.left
  obtain ⟨d,l,s⟩ := o.right
  refine ⟨p,x,y,a,b,c,d,⟨o.red,o.blue,k,l,fun i j ij ↦ ⟨r i j ij,s i j ij⟩,
    o.early,o.late⟩,fun i ↦ ?_⟩
  obtain ⟨f,g⟩ := cyc o.red (o.early i i le_rfl) (t i).1 (t i).2
  exact ⟨(rev (rr o.red) f).trans (rd o.red),g⟩

/-- All four labels can be chosen before the length. The root may depend on n. -/
def FiniteRoots (M : code.Rep X) :=
  ∃ a b c d, ∀ n : ℕ, ∃ (p : X) (x y : Fin n → X), OrderedRoot M p x y a b c d

theorem forcedFiniteRoots [Nonempty X] (M : code.Rep X) : FiniteRoots M := by
  classical
  obtain ⟨Y,R,_,_,_,copy,h⟩ := forcedRoot M
  obtain ⟨p,x,y,a,b,c,d,o⟩ := h.ordered
  refine ⟨a,b,c,d,fun n ↦ ?_⟩
  let s (i : Fin n) := x i
  let t (i : Fin n) := y i
  let F := insert p ((Finset.univ.image s) ∪ (Finset.univ.image t))
  have P : p ∈ F := Finset.mem_insert_self _ _
  have S (i : Fin n) : x i ∈ F := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ i)))
  have T (i : Fin n) : y i ∈ F := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  obtain ⟨f,g⟩ := copy F
  exact ⟨f p,f ∘ s,f ∘ t,⟨o.red,o.blue,o.first,o.second,
    fun i j ij ↦ ⟨(g _ (S i) _ (S j)).trans (o.chains _ _ ij).1,
      (g _ (T i) _ (T j)).trans (o.chains _ _ ij).2⟩,
    fun i j le ↦ (g _ (S i) _ (T j)).trans (o.early _ _ le),
    fun i j lt ↦ (g _ (S i) _ (T j)).trans (o.late _ _ lt)⟩,
    fun i ↦ ⟨(g _ P _ (S i)).trans (o.anchor _).1,(g _ (T i) _ P).trans (o.anchor _).2⟩⟩

theorem catalogFiniteRoots {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    FiniteRoots (sound.repOfNetwork sat) := by
  let : Nonempty X := ⟨root⟩
  exact forcedFiniteRoots _

theorem extendRoot [Nonempty X] (M : code.Rep X) (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ ∃ (p : Y) (x y : I → Y) (a b c d : ℕ),
        OrderedRoot R p x y a b c d ∧ UniformOver R e x ∧ UniformOver R e y := by
  obtain ⟨Z,S,f,inj,old,_,h⟩ := forcedRoot M
  obtain ⟨p,x,y,a,b,c,d,o⟩ := h.ordered
  obtain ⟨Y,R,e,m,s,x',y',g,r,w,q⟩ := o.toOrderedHalfGraph.extendWith
    (fun z i j ↦ z = p → i = 3 - a ∧ j = a)
    (by rintro _ i rfl; exact ⟨rev o.red (o.anchor i).1,(o.anchor i).2⟩) I
  exact ⟨Y,R,e ∘ f,m.comp inj,fun i j ↦ (s _ _).trans (old i j),e p,x',y',a,b,c,d,
    ⟨g,fun i ↦ ⟨(rev (rr o.red) (q p i rfl).1).trans (rd o.red),(q p i rfl).2⟩⟩,
    fun z ↦ r (f z),fun z ↦ w (f z)⟩

theorem representable_iff_orderedRoot (I : Type) [LinearOrder I] :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (R : code.Rep Y) (p : Y) (x y : I → Y) (a b c d : ℕ),
        OrderedRoot R p x y a b c d := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    obtain ⟨Y,R,_,_,_,p,x,y,a,b,c,d,t,_⟩ := extendRoot M I
    exact ⟨Y,R,p,x,y,a,b,c,d,t⟩
  rintro ⟨Y,R,p,_⟩
  exact ⟨Y,⟨p⟩,⟨R⟩⟩

end RACatalog.S0N2.RA79
