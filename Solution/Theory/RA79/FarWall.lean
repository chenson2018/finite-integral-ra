/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Universal

/-!
# Moving from a wall with finitely many centres to one with infinitely many

Suppose a point p is red to all but finitely many members of a wall.
For any second wall which, together with the first, meets every signed
neighbourhood infinitely often, every red neighbour of p must have
infinite degree into the second wall.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

/-- If p is red to almost all of A then every red neighbour x of p
has infinitely many contacts in B of the sign of p at x. -/
theorem oppositeDegree {A B : X → Prop} {p x}
    (both : ∀ x d, Red d → Set.Infinite {y | M.L x y = d ∧ (A y ∨ B y)})
    (almost : Set.Finite {y | A y ∧ ¬ Red (M.L p y)}) (xp : Red (M.L x p)) :
    Set.Infinite {y | B y ∧ ¬ A y ∧ M.L x y = M.L x p} := by
  apply otherWall M (both x _ xp)
  exact almost.subset (fun _ t ↦ ⟨t.1,comparable M xp rfl t.2⟩)

theorem oppositeCentres {A B : X → Prop} {p} (ap : A p) (a : Block M A)
    (both : ∀ x d, Red d → Set.Infinite {y | M.L x y = d ∧ (A y ∨ B y)})
    (almost : Set.Finite {y | A y ∧ ¬ Red (M.L p y)}) :
    (Centres M B).Infinite := by
  obtain ⟨d,rd,no⟩ := a p ap
  apply (both p d rd).mono
  rintro x ⟨px,inA | inB⟩
  · exact (no x inA px).elim
  have xp := reverseRed M (px.symm ▸ rd : Red (M.L p x))
  exact ⟨inB,fun fin ↦ oppositeDegree M both almost xp
    (Set.Finite.subset fin fun _ t ↦ ⟨t.1,t.2.2.symm ▸ xp⟩)⟩

namespace Frame

variable {M} (P : Frame M)

/-- A single point in the lower class red to the whole upper class
forces infinitely many centres in the wall. -/
theorem centresOfUniversal {u} (hu : P.Universal u) : (Centres M P.W).Infinite := by
  classical
  obtain ⟨d,rd,no⟩ := P.forward.low u hu.1
  intro fin
  obtain ⟨z,out,uz,nh⟩ := (P.forward.escape fin.toFinset u rd).1
  have wz := ((P.forward.cover z).resolve_left fun t ↦ no z t uz).resolve_left nh
  have zu := reverseRed M (uz.symm ▸ rd : Red (M.L u z))
  exact out (fin.mem_toFinset.mpr ⟨wz,fun s ↦ P.degreeOfMiss zu (P.missed hu zu)
    (Set.Finite.subset s fun _ t ↦ ⟨t.1,t.2.symm ▸ zu⟩)⟩)

theorem highOfFinite (fin : (Centres M P.W).Finite) : P.HighAvailable := by
  by_contra h
  obtain ⟨p,a,_,pa,r⟩ := P.universalTail h
  have ne : p ≠ a := by rintro rfl; rw [M.L_self] at pa; unfold Red at pa; omega
  obtain ⟨v,pv,av⟩ := bracket M pa (.inl rfl) ne
  exact P.centresOfUniversal (r v pv av) fin

theorem lowOfFinite (fin : (Centres M P.W).Finite) : P.LowAvailable := by
  apply P.dualAvailableHigh.mp
  apply (BlueDual.reflect P).highOfFinite
  exact fin.subset fun x t ↦ ⟨t.1,mt (BlueDual.sparse P x).mpr t.2⟩

theorem oppositeOfFinite [Nonempty X] (s : P.FiniteLinks) (fin : (Centres M P.W).Finite)
    (Q : Frame M)
    (both : ∀ x d, Red d → Set.Infinite {y | M.L x y = d ∧ (P.W y ∨ Q.W y)}) :
    (Centres M Q.W).Infinite := by
  obtain ⟨p,wp,ip⟩ := P.infiniteDegreeOfThin s.lower
  have full := (P.completeWall s (P.lowOfFinite fin) (P.highOfFinite fin)).2 p
  apply oppositeCentres M wp P.wall both
  exact fin.subset fun _ t ↦ ⟨t.1,fun sp ↦ t.2 (full _ wp ip t.1 sp)⟩

end Frame

/-- An internal edge with two endpoints of infinite degree. -/
def AdjacentCentres (A : X → Prop) :=
  ∃ x y, x ∈ Centres M A ∧ y ∈ Centres M A ∧ Red (M.L x y)

theorem Frame.finiteLinksOf {M : code.Rep X} (P : Frame M)
    (none : ¬ Nested M) (fin : (LinkedCentres M P.W).Finite) : P.FiniteLinks :=
  ⟨fin,fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inl rfl),t⟩,
    fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inr rfl),t⟩,fun ⟨T,t⟩ ↦ none ⟨_,T,P.richW,t⟩⟩

theorem Frame.otherCentres {M : code.Rep X} (P : Frame M) [Nonempty X]
    (none : ¬ Nested M) (fin : (Centres M P.W).Finite) :
    ∃ Q : Frame M, P.forward.Follows Q.forward ∧ (Centres M Q.W).Infinite := by
  obtain ⟨Q,f,both⟩ := P.twoWalls none
  exact ⟨Q,f,P.oppositeOfFinite (P.finiteLinksOf none (fin.subset fun _ t ↦ t.1)) fin Q both⟩

theorem manyCentres [Nonempty X] :
    ∃ A, Rich M A ∧ (Centres M A).Infinite := by
  classical
  by_cases n : Nested M
  · obtain ⟨A,T,r,sub,i,w⟩ := n
    refine ⟨A,r,(i.mono fun x tx ↦ ⟨sub x tx,fun fin ↦ ?_⟩)⟩
    unfold SparseAt at fin
    obtain ⟨z,out,az,t⟩ := w (insert x fin.toFinset)
    exact out (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨az,t x (by simp) tx⟩))
  obtain ⟨root⟩ := ‹Nonempty X›
  obtain ⟨P,_⟩ := avoidSign M root (.inl rfl)
  by_cases fin : (Centres M P.W).Finite
  · obtain ⟨Q,_,i⟩ := P.otherCentres n fin
    exact ⟨_,Q.richW,i⟩
  exact ⟨_,P.richW,fin⟩

theorem catalogManyCentres {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ A, Rich R A ∧ (Centres R A).Infinite := by
  have : Nonempty X := ⟨root⟩
  exact manyCentres _

end RACatalog.S0N2.RA79
