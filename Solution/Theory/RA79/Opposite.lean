/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.LowAnchor

/-!
# A centre with two opposite infinite stars for 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X}

namespace BlueDual

theorem twice (M : code.Rep X) : dual (dual M) = M := by
  cases M
  unfold dual
  congr
  funext x y
  exact invol _

theorem privateTriangles (priv : PrivateTriangles M) : PrivateTriangles (dual M) := by
  simpa only [PrivateTriangles,Private,Page,dual,red] using priv

theorem low (P : Frame M) (x : X) : (reflect P).forward.L x ↔ P.forward.H x := by
  change swap (P.f x) = 3 ↔ P.f x = 4
  unfold swap
  split_ifs <;> omega

end BlueDual

namespace Frame

variable (P : Frame M)

/-- The two walls share a point, and together receive infinitely many
contacts of each sign from every vertex. -/
def SharedWall :=
  ∃ Q : Frame M, (∃ x, P.W x ∧ Q.W x) ∧
    ∀ x d, Red d → Set.Infinite {y | M.L x y = d ∧ (P.W y ∨ Q.W y)}

theorem reflectShared (h : (BlueDual.reflect P).SharedWall) : P.SharedWall := by
  obtain ⟨Q,m,both⟩ := h
  have q : ∃ R : Frame M, R.W = Q.W := by
    have aux : ∃ R : Frame (BlueDual.dual (BlueDual.dual M)), R.W = Q.W :=
      ⟨BlueDual.reflect Q,rfl⟩
    rwa [BlueDual.twice] at aux
  obtain ⟨R,e⟩ := q
  refine ⟨R,?_,fun x d rd ↦ ?_⟩
  · rw [e]
    exact m
  rw [e]
  apply (both x d rd).mono
  rintro y ⟨xy,w⟩
  exact ⟨(BlueDual.invol _).symm.trans ((congrArg BlueDual.swap xy).trans
    (BlueDual.fixed rd)),w⟩

private theorem disjointLow (no : ¬ P.SharedWall) (Q : Frame M)
    (small : Set.Finite {x | P.forward.L x ∧ Q.forward.L x}) :
    ∀ x, P.W x → ¬ Q.W x := by
  classical
  intro x wx vx
  apply no
  refine ⟨Q,⟨x,wx,vx⟩,fun y d rd ↦ ?_⟩
  let R (i : Bool) := if i then P.forward else Q.forward
  have s : Set.Finite {t | ∀ i, (R i).L t} :=
    small.subset (fun _ h ↦ ⟨h true,h false⟩)
  apply (wallUnion M R s y rd).mono
  rintro t ⟨yt,i,w⟩
  cases i
  · exact ⟨yt,.inr w⟩
  · exact ⟨yt,.inl w⟩

private theorem disjointHigh (no : ¬ P.SharedWall) (Q : Frame M)
    (small : Set.Finite {x | P.forward.H x ∧ Q.forward.H x}) :
    ∀ x, P.W x → ¬ Q.W x := by
  apply (BlueDual.reflect P).disjointLow (mt P.reflectShared no) (BlueDual.reflect Q)
  exact small.subset (fun x h ↦ ⟨(BlueDual.low P x).mp h.1,(BlueDual.low Q x).mp h.2⟩)

private theorem lastSparse (none : ¬ Nested M) (no : ¬ P.SharedWall)
    {x y z} (wx : P.W x) (wy : P.W y) (sz : SparseAt M P.W z)
    (xy : M.L x y = 3) (yz : M.L y z = 3) (xz : Red (M.L x z)) : False := by
  have thin : ¬ NestedIn M P.forward.L :=
    fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inl rfl),t⟩
  obtain ⟨Q,lz,_,avoid,r⟩ := P.separateSign thin sz (reverseRed M xz)
  have skip := P.disjointLow no Q (thinMeet M thin r)
  have hx := ((Q.forward.cover x).resolve_left (avoid x rfl)).resolve_right (skip x wx)
  rcases Q.forward.cover y with l | h | w
  · exact Q.forward.cut _ _ hx l xy
  · exact Q.forward.cut _ _ h lz yz
  · exact skip y wy w

/-- A blue path with a red shortcut in a star forest has a leaf at
one endpoint. Use the cut at that leaf, reversing blue if necessary. -/
theorem sharedOfPath (priv : PrivateTriangles M) {x y z}
    (wx : P.W x) (wy : P.W y) (wz : P.W z)
    (xy : M.L x y = 3) (yz : M.L y z = 3) (xz : Red (M.L x z)) : P.SharedWall := by
  by_contra no
  have none := notNestedOfPrivate M priv
  rcases starOfRich M priv P.richW _ _ wx wz xz with a | b
  · have sx : SparseAt M P.W x :=
      (Set.finite_singleton z).subset (fun _ t ↦ a _ t.1 t.2)
    have rev {u v} (uv : M.L u v = 3) : (BlueDual.dual M).L v u = 3 := by
      change BlueDual.swap (M.L v u) = 3
      rw [flip M (.inl rfl) uv]
      rfl
    exact (BlueDual.reflect P).lastSparse (mt (BlueDual.nested M).mp none)
      (mt P.reflectShared no) wz wy ((BlueDual.sparse P x).mpr sx) (rev yz) (rev xy)
      ((BlueDual.red _).mpr (reverseRed M xz))
  · have sz : SparseAt M P.W z :=
      (Set.finite_singleton x).subset (fun _ t ↦ b _ t.1 t.2)
    exact P.lastSparse none no wx wy sz xy yz xz

private theorem sharedOfFull [Nonempty X] (priv : PrivateTriangles M)
    (full : FullInto M P.W P.forward.L) : P.SharedWall := by
  by_contra no
  have none := notNestedOfPrivate M priv
  have thin : ¬ NestedIn M P.forward.L :=
    fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inl rfl),t⟩
  obtain ⟨y,wy,sy,below⟩ := P.lowAnchor priv (P.disjointHigh no) full
  obtain ⟨x,z,wx,_,wz,xy,yz,xz⟩ := P.wallPath thin sy below ∅
  exact no (P.sharedOfPath priv wx wy wz xy yz xz)

/-- Every frame has a partner sharing an infinite-degree centre. -/
theorem sharedWall [Nonempty X] (priv : PrivateTriangles M) : P.SharedWall := by
  rcases P.forward.fullSide (starOfRich M priv P.richW) with a | a
  · exact P.sharedOfFull priv a
  apply P.reflectShared
  apply (BlueDual.reflect P).sharedOfFull (BlueDual.privateTriangles priv)
  intro x wx d rd
  obtain ⟨y,hy,xy⟩ := a x wx d rd
  exact ⟨y,(BlueDual.low P y).mpr hy,(congrArg BlueDual.swap xy).trans (BlueDual.fixed rd)⟩

/-- The common centre has infinitely many neighbours of one sign
in the first wall and of the opposite sign in the second wall. -/
theorem oppositeFans [Nonempty X] (priv : PrivateTriangles M) :
    ∃ (Q : Frame M) (x : X) (d e : ℕ), P.W x ∧ Q.W x ∧ Red d ∧ Red e ∧ d ≠ e ∧
      Set.Infinite {y | P.W y ∧ ¬ Q.W y ∧ M.L x y = d} ∧
      Set.Infinite {y | Q.W y ∧ ¬ P.W y ∧ M.L x y = e} := by
  obtain ⟨Q,⟨x,a,b⟩,both⟩ := P.sharedWall priv
  obtain ⟨d,e,rd,re,n,s,t,_⟩ := oppositeStars M P.wall Q.wall both a b
  exact ⟨Q,x,d,e,a,b,rd,re,n,s,t⟩

end Frame

end RACatalog.S0N2.RA79
