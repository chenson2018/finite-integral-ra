/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LocalShortcut

/-! # Every representation has a mixed half-graph or a rooted one in an extension -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover PageCover.Vertex
variable {X : Type*} {M : code.Rep X} {J K L : Vertex M} {b d : ℕ}

namespace PageCover.Vertex.LocalMotion

theorem back (g : LocalMotion d b J K L) (nr : ¬ ManyRootExtension M) :
    ReflectsAt M J.val (7 - b) :=
  reflectsOfCover nr g.p.mid.centre.cover K.property L.property g.p.ends.1 g.p.inner

/-- Maximize the extreme contacts of a predecessor of J with other
centres missing J. Going back four times retains all such contacts,
then adds B to the row. -/
theorem impossible (g : LocalMotion d b J K L) (nr : ¬ ManyRootExtension M)
    (nm : ¬ EndPattern M) : False := by
  let T := {F : Vertex M | ¬ EndFrom M F.val J.val (7 - b) ∧
    ∃ H V, LocalMotion d b F H V}
  obtain ⟨E,W,l,_,ek,maximal⟩ := g.p.maximalBefore nr nm T
  have v := g.prev nr nm l ek
  obtain ⟨D,Y,t⟩ := v.before nr nm
  obtain ⟨C,U,r⟩ := t.before nr nm
  rw [bd g.p.blue] at r
  obtain ⟨B,Z,q⟩ := r.before nr nm
  obtain ⟨A,P,p⟩ := q.before nr nm
  rw [bd g.p.blue] at p
  obtain ⟨aj,sign,bj,eb⟩ := p.shortcut nr nm q r t v (g.back nr)
  rw [bd g.p.blue] at aj eb
  obtain ⟨R,a⟩ := g.prepend nr nm (by rw [← bd g.p.blue]; exact p.p.left) aj sign
  have u : LocalMotion d (7 - (7 - b)) J K L := by rwa [bd g.p.blue]
  have ak := a.chord u
  have atB := a.p.left
  have ab := p.p.ends.1.sample p.p.left
  rw [bd g.p.blue] at ak atB ab
  have inc : ∀ F ∈ T, EndFrom M E.val F.val b → EndFrom M A.val F.val b := by
    rintro F ⟨fj,H,V,h⟩ ef
    have ef' : EndFrom M E.val F.val (7 - (7 - b)) := by rwa [bd g.p.blue]
    have dir := v.parallel nr nm h.p.left ef' fj
    have e := v.p.left
    rw [bd g.p.blue] at e
    obtain ⟨_,w⟩ := h.prepend nr nm e ef dir
    have z := (p.shortcut nr nm q r t w (h.back nr)).1
    rwa [bd g.p.blue] at z
  have q' : LocalMotion d b B C Z := by rwa [bd g.p.blue] at q
  exact eb (maximal A atB aj ak inc B ⟨bj,C,Z,q'⟩ ab)

end PageCover.Vertex.LocalMotion

theorem manyOrEndPattern [Nonempty X] (M : code.Rep X) : ManyRootExtension M ∨ EndPattern M := by
  by_contra! h
  obtain ⟨I,J,A,b,p⟩ := forcedLocalCentre M h.1 h.2
  obtain ⟨d,s⟩ := LocalSign.across p.ends h.1 h.2 p.blue p.left p.right
  exact LocalMotion.impossible (d := d) (b := b) (L := A) ⟨p,s⟩ h.1 h.2

theorem rootOrEndPattern [Nonempty X] (M : code.Rep X) : RootInExtension M ∨ EndPattern M :=
  (manyOrEndPattern M).imp_left ManyRootExtension.single

theorem rootOrMixedAtEnd [Nonempty X] (M : code.Rep X) : RootInExtension M ∨ MixedAtEnd M :=
  (rootOrEndPattern M).imp_right EndPattern.mixed

theorem rootOrMixed [Nonempty X] (M : code.Rep X) : RootInExtension M ∨ MixedHalf M :=
  (rootOrMixedAtEnd M).imp_right MixedAtEnd.mixed

theorem catalogRootOrMixed {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let M := sound.repOfNetwork sat
    RootInExtension M ∨ MixedHalf M := by
  let : Nonempty X := ⟨root⟩
  exact rootOrMixed _

theorem representable_iff_rootOrMixed :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y), AnchoredHalf R ∨ MixedHalf R := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    rcases rootOrMixed M with ⟨Y,R,e,_,_,_,t⟩|t
    · exact ⟨Y,⟨e (Classical.choice h)⟩,R,.inl t⟩
    exact ⟨X,h,M,.inr t⟩
  rintro ⟨Y,h,R,_⟩
  exact ⟨Y,h,⟨R⟩⟩

end RACatalog.S0N2.RA79
