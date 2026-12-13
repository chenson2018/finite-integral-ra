/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LocalChain
public import Solution.Theory.RA79.MaximalEnd
import Mathlib.Order.Zorn

/-! # Maximal extreme contacts among predecessors of a local centre -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {J K : Vertex M} {b : ℕ}

/-- Extreme contacts survive clustering in their first argument.
The columns need not be ends. -/
theorem maximalEndContact {S : Set (Vertex M)}
    (shape : ∀ E, E ∈ S ↔ E.EndAt b ∧ EndFrom M E.val J.val b ∧ EndFrom M E.val K.val b)
    (ne : S.Nonempty) (T : Set (Vertex M)) :
    ∃ I ∈ S, ∀ Q ∈ S,
      (∀ F ∈ T, EndFrom M I.val F.val b → EndFrom M Q.val F.val b) →
      ∀ F ∈ T, EndFrom M Q.val F.val b → EndFrom M I.val F.val b := by
  classical
  let row (E : Vertex M) := {F ∈ T | EndFrom M E.val F.val b}
  let R := row '' S
  have bound (c : Set (Set (Vertex M))) (sub : c ⊆ R) (h : IsChain (· ⊆ ·) c)
      (n : c.Nonempty) : ∃ ub ∈ R, ∀ s ∈ c, s ⊆ ub := by
    have : Nonempty c := n.to_subtype
    have : IsDirectedOrder c := ⟨h.directedOn.directed_val⟩
    choose E mem eq using fun i : c ↦ show ∃ E ∈ S, row E = i.val from sub i.property
    have p (i : c) := (shape _).mp (mem i)
    let U := Ultrafilter.of (atTop : Filter c)
    obtain ⟨A,_,test⟩ := cluster (fun i ↦ (E i).val) U
    have e : EndLimit M A b := by
      intro G
      obtain ⟨i,t⟩ := (test G).exists
      obtain ⟨z,o,w⟩ := (p i).1 G
      exact ⟨z,o,fun x m ↦ ⟨(t x m).trans (w x m).1,(w x m).2⟩⟩
    let I : Vertex M := ⟨A,e.limit⟩
    have keep (F : Vertex M) (a : ∀ᶠ i in atTop, EndFrom M (E i).val F.val b) :
        EndFrom M I.val F.val b := by
      intro G
      obtain ⟨i,t,u⟩ := ((test G).and (a.filter_mono (Ultrafilter.of_le _))).exists
      obtain ⟨z,o,v,w,r⟩ := u G
      exact ⟨z,o,v,fun x m ↦ (t x m).trans (w x m),r⟩
    have m : I ∈ S := (shape _).mpr ⟨e,keep J (.of_forall fun i ↦ (p i).2.1),
      keep K (.of_forall fun i ↦ (p i).2.2)⟩
    refine ⟨row I,⟨I,m,rfl⟩,?_⟩
    intro s hs F f
    let j : c := ⟨s,hs⟩
    have hit (i : c) (l : j ≤ i) : F ∈ row (E i) := by rw [eq]; exact l f
    exact ⟨(hit j le_rfl).1,keep F ((eventually_ge_atTop j).mono fun i l ↦ (hit i l).2)⟩
  obtain ⟨E,m⟩ := ne
  obtain ⟨_,_,⟨I,i,rfl⟩,maxi⟩ := zorn_subset_nonempty R bound _ ⟨E,m,rfl⟩
  refine ⟨I,i,fun Q q inc F f a ↦ ?_⟩
  have le : row I ⊆ row Q := fun H h ↦ ⟨h.1,inc H h.1 h.2⟩
  exact (maxi (show row Q ∈ R from ⟨Q,q,rfl⟩) le (show F ∈ row Q from ⟨f,a⟩)).2

namespace LocalCentre
variable {L E : Vertex M} (p : LocalCentre J K L b)
    (nr : ¬ ManyRootExtension M) (nm : ¬ EndPattern M)
include p nr nm

/-- An extreme contact with both J and K determines the direction of the
return at E and gives ordinary contact tests between the two outer ends. -/
theorem beforeOfHits (e : E.EndAt b) (ej : EndFrom M E.val J.val b)
    (ek : EndFrom M E.val K.val b) :
    ∃ R, LocalCentre E J R (7 - b) ∧ Forces M K.val E.val ∧ Forces M E.val K.val := by
  have ej' : EndFrom M E.val J.val (7 - (7 - b)) := by rwa [bd p.blue]
  have a := (acrossOfHit (br p.blue) (fun h ↦ nm (.inl h)) p.left ej').2
  have u := acrossOfHit p.blue (fun h ↦ nm (.inl h)) e (a.sample p.left)
  have shared := ((p.ends.1.pair u.1).sample p.left).fromSupport.often
  have ke := ek.fromSupport.forcesOfOften nr shared.symm
  have v := ke.fromLimit K.property
  obtain ⟨R,q⟩ := u.choose nr nm p.blue p.left e
  exact ⟨R,q.resolve_left (fun x ↦ p.independent x nr v),ke,v.forcesOfOften nr shared⟩

/-- Choose a predecessor whose extreme contacts on T are maximal among
all ends of colour b meeting both J and K at that end. -/
theorem maximalBefore (T : Set (Vertex M)) :
    ∃ E R, LocalCentre E J R (7 - b) ∧ Forces M K.val E.val ∧ Forces M E.val K.val ∧
      ∀ Q : Vertex M, Q.EndAt b → EndFrom M Q.val J.val b → EndFrom M Q.val K.val b →
        (∀ F ∈ T, EndFrom M E.val F.val b → EndFrom M Q.val F.val b) →
        ∀ F ∈ T, EndFrom M Q.val F.val b → EndFrom M E.val F.val b := by
  let S := {E : Vertex M | E.EndAt b ∧ EndFrom M E.val J.val b ∧ EndFrom M E.val K.val b}
  obtain ⟨I,U,i,_,ik⟩ := p.before nr nm
  have h := i.left
  have j := i.ends.1.sample h
  rw [bd p.blue] at h j
  have n : S.Nonempty := ⟨I,h,j,(ik.atEnd b).sample h⟩
  obtain ⟨E,⟨e,ej,ek⟩,maximal⟩ := maximalEndContact (J := J) (K := K) (b := b)
    (fun _ ↦ Iff.rfl) n T
  obtain ⟨R,r,ke,ek'⟩ := p.beforeOfHits nr nm e ej ek
  exact ⟨E,R,r,ke,ek',fun Q q qj qk ↦ maximal Q ⟨q,qj,qk⟩⟩

end LocalCentre
end RACatalog.S0N2.RA79.PageCover.Vertex
