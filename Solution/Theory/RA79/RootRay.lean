/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootSwitch
public import Solution.Theory.RA79.GapRoot

/-! # Red contact rays at roots with finitely many gaps -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts
namespace IntervalEdge

variable {X : Type*} {M : code.Rep X} {x y p q u : X} {d b : ℕ}

theorem extremeAvoids (f : (Gaps M x).Finite) (k : Blue b)
    (e : Extreme M f.toFinset b p) : p ∉ Gaps M x := by
  intro h
  have := e p (f.mem_toFinset.mpr h)
  rw [M.L_self] at this
  unfold Red Blue at *
  omega

theorem beyondAvoids (f : (Gaps M x).Finite) (k : Blue b)
    (e : Extreme M f.toFinset b p) (pq : M.L p q = b) : q ∉ Gaps M x := by
  intro h
  have := e q (f.mem_toFinset.mpr h)
  rw [flip M k pq] at this
  unfold Red Blue at *
  omega

/-- When p is extreme over every exceptional neighbour, a bracket
witness beyond p can be used to switch at y. -/
private theorem acrossExtreme (f : (Gaps M x).Finite) (g : ConvexAt M x d y)
    (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (s : Side M x y p d b)
    (lo : Extreme M f.toFinset (7 - b) p) :
    Side M x p y (3 - d) (7 - b) := by
  obtain ⟨q,i,pq⟩ := bracket M (rr r) (br k) (oppositeOutside (rr r) (e.trans (rd r).symm)).1
  have qp := (flip M (br k) pq).trans (bd k)
  have t := convexOfNotMem r i (beyondAvoids f (br k) lo pq)
  exact ⟨q,i,flip M k (switchAt g t r k a e h s i qp),fun z ↦ rb z (br k) pq⟩

/-- A convex neighbour cannot have red tails in both directions. -/
theorem uniqueEndFinite (f : (Gaps M x).Finite) (g : ConvexAt M x d y)
    (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (t : Tail M x d y b) (w : Tail M x d y (7 - b)) : False := by
  classical
  obtain ⟨u,i,yu⟩ := bracket M r k (oppositeOutside r a).1
  have n : ¬ Red (M.L y u) := fun z ↦ rb z k yu
  obtain ⟨p,j,lo,h⟩ := farContact r (br k) w (insert u f.toFinset)
  obtain ⟨q,l,hi,z⟩ := farContact r k t (insert u f.toFinset)
  have low : Extreme M f.toFinset (7 - b) p := fun _ m ↦ lo _ (Finset.mem_insert_of_mem m)
  have high : Extreme M f.toFinset b q := fun _ m ↦ hi _ (Finset.mem_insert_of_mem m)
  have up := (lo u (by simp)).resolve_left (comparable M r i j)
  have uq := (hi u (by simp)).resolve_left (comparable M r i l)
  have s := acrossExtreme f g r k a j h ⟨u,i,(flip M (br k) up).trans (bd k),n⟩ low
  have v := acrossExtreme f g r (br k) a l z ⟨u,i,flip M k uq,n⟩ (by rw [bd k]; exact high)
  have ne : p ≠ q := by
    rintro rfl
    unfold Blue at k
    omega
  have j' := j.trans (rd r).symm
  have l' := l.trans (rd r).symm
  obtain ⟨c,m,pc,qc⟩ := sharedBlue (rr r) j' l' ne
  have fp := convexOfNotMem (rr r) j' (extremeAvoids f (br k) low)
  have fq := convexOfNotMem (rr r) l' (extremeAvoids f k high)
  have A := forcedAt fp (rr r) (br k) j' a (reverseRed M h) s m pc
  have B := forcedAt fq (rr r) (br (br k)) l' a (reverseRed M z) v m qc
  unfold Blue at k
  omega

/-- At a convex neighbour, red contacts cannot surround a blue one. -/
theorem rayFinite (f : (Gaps M x).Finite) (g : ConvexAt M x d y)
    (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (i : M.L x u = d) (n : ¬ Red (M.L y u))
    (j : M.L x q = d) (pu : M.L p u = b) (uq : M.L u q = b) :
    ¬ Red (M.L y q) := by
  intro z
  have o := oppositeOutside r a
  exact uniqueEndFinite f g r k a (tailOf r k o g j z i uq n)
    (tailOf r (br k) o g e h i (flip M k pu) n)

end IntervalEdge
end RACatalog.S0N2.RA79
