/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootRay

/-! # Gaps on the edges of red triangles -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts
namespace IntervalEdge

variable {X : Type*} {M : code.Rep X} {x y p : X} {d b : ℕ}

/-- At a root with finitely many gaps the switching law holds for
every pair of nonexceptional neighbours joined by a red edge. -/
theorem acrossFinite (f : (Gaps M x).Finite) (ny : y ∉ Gaps M x) (np : p ∉ Gaps M x)
    (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (s : Side M x y p d b) :
    Side M x p y (3 - d) (7 - b) := by
  classical
  have e' := e.trans (rd r).symm
  have fy := convexOfNotMem r a ny
  have fp := convexOfNotMem (rr r) e' np
  obtain ⟨c,l,u,i,yu,n⟩ := chooseSide (rr r) e' a (reverseRed M h)
  by_cases eq : c = 7 - b
  · exact ⟨u,i,yu.trans eq,n⟩
  have ub := yu.trans (show c = b by unfold Blue at *; omega)
  -- Take a sufficiently low red contact of p. Its blue contacts
  -- are below p, whereas y's blue contacts are above p.
  have tail := tailOf (rr r) (br k) (oppositeOutside (rr r) e') fp a (reverseRed M h)
    i (flip M k ub) n
  obtain ⟨q,j,lo,z⟩ := farContact (rr r) (br k) tail (insert y (insert u f.toFinset))
  have low : Extreme M f.toFinset (7 - b) q :=
    fun _ m ↦ lo _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
  have uq := (lo u (by simp)).resolve_left (comparable M (rr r) i j)
  have qu := (flip M (br k) uq).trans (bd k)
  have ne : y ≠ q := by
    intro eq
    have yq := (lo y (by simp)).resolve_left (comparable M (rr r) a j)
    rw [eq,M.L_self] at yq
    unfold Blue at k
    omega
  obtain ⟨t,m,qt⟩ := bracket M r (br k) (oppositeOutside r j).1
  have tq := (flip M (br k) qt).trans (bd k)
  have ft := convexOfNotMem (rr r) (m.trans (rd r).symm) (beyondAvoids f (br k) low qt)
  have tp := switchAt fp ft (rr r) k e' j z ⟨u,i,qu,n⟩ (m.trans (rd r).symm) tq
  obtain ⟨v,w,yv,qv⟩ := sharedBlue r a j ne
  have fq := convexOfNotMem r j (extremeAvoids f (br k) low)
  have pv := forcedAt fy r k a e h s w yv
  have vp := forcedAt fq r (br k) j e (reverseRed M z)
    ⟨t,m,flip M k tp,fun h ↦ rb h (br k) qt⟩ w qv
  unfold Blue at k
  omega

/-- At one page of a red edge, switching the endpoints preserves the side. -/
theorem alongFinite (f : (Gaps M x).Finite) (ny : y ∉ Gaps M x)
    (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (e : M.L x p = d) (h : Red (M.L y p)) (s : Side M x y p d b) :
    Side M y x p (3 - d) b := by
  obtain ⟨u,i,pu,n⟩ := s
  have ne : y ≠ u := by
    intro eq
    rw [← eq,a] at i
    unfold Red at r
    omega
  obtain ⟨q,j,uq⟩ := bracket M (rr r) k ne
  have yp := (cyc (rr r) a (show Red (M.L x p) from e.symm ▸ r) h).2
  refine ⟨q,j,step M k pu uq (comparable M (rr r) yp j),fun z ↦ ?_⟩
  exact rayFinite f (convexOfNotMem r a ny) r k a e h i n
    ((cyc (rr r) a z (j.symm ▸ rr r)).1.trans (rd r)) pu uq (j.symm ▸ rr r)

/-- The three cyclic sides would have to reverse an odd number of times. -/
theorem triangleFinite (f : (Gaps M x).Finite) (g : (Gaps M y).Finite) (l : (Gaps M p).Finite)
    (xy : y ∉ Gaps M x) (xp : p ∉ Gaps M x) (yx : x ∉ Gaps M y)
    (yp : p ∉ Gaps M y) (px : x ∉ Gaps M p) (py : y ∉ Gaps M p)
    (r : Red d) (a : M.L x y = 3 - d) (e : M.L x p = d) (h : M.L p y = d) : False := by
  have yx' := (rev (rr r) a).trans (rd r)
  have px' := rev r e
  have yp' := rev r h
  have a' := e.trans (rd r).symm
  have h' := h.trans (rd r).symm
  have yx'' := yx'.trans (rd r).symm
  have ry : Red (M.L y p) := yp'.symm ▸ rr r
  have rp : Red (M.L p y) := h.symm ▸ r
  have rx : Red (M.L x y) := a.symm ▸ rr r
  obtain ⟨b,k,s⟩ := chooseSide r a e ry
  have t := acrossFinite f xy xp r k a e ry s
  have u := alongFinite f xp (rr r) (br k) a' a rp t
  rw [rd r] at u
  have v := acrossFinite l px py r (br k) px' h rx u
  have w := alongFinite l py (rr r) (br (br k)) h' px' (reverseRed M rx) v
  rw [rd r] at w
  have z := acrossFinite g yp yx r (br (br k)) yp' yx'
    (reverseRed M (show Red (M.L x p) from e.symm ▸ r)) w
  obtain ⟨q,i,m,n⟩ := alongFinite g yx (rr r) (br (br (br k))) yx'' yp' (e.symm ▸ r) z
  rw [rd r] at i
  have := forcedAt (convexOfNotMem r a xy) r k a e ry s i n
  unfold Blue at k
  omega

end IntervalEdge
end RACatalog.S0N2.RA79
