/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathTerminal
public import Solution.Theory.RA79.PathFixed
public import Solution.Theory.RA79.PathLifting

/-!
# Sampling two disjoint paths

A terminal pair of classes admits a separator for both classes simultaneously.
In a signed square on those classes, no probe can see a vertex from each side
in red.  Each of the four joint signs may use its own coupling.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph.TwoTrees
open Deletion
variable {X : Type*} {M : code.Rep X} {b c d e n : ℕ} {p : ℕ → Node M b}
    {x y z w : Node M b} {H L A B P W : Ultrafilter X}

theorem apart (s : ¬ (graph M b).Reachable x y) (u : (graph M b).Reachable x z)
    (v : (graph M b).Reachable y w) : ¬ (graph M b).Adj z w :=
  fun f ↦ s (u.trans (f.reachable.trans v.symm))

theorem absent (a : Segment p n) (k : Blue b) (no : ¬ HasSix M b)
    (i j : ℕ) (t : i + 1 < j) (u : j ≤ n) : ¬ (graph M b).Adj (p i) (p j) := by
  intro f
  have := a.adjacent k no (by omega) u f
  omega

theorem missing (k : Blue b) (u : represents x H) (v : represents y L)
    (hx : side x = c) (ly : side y = 7 - c) (t : Blue c)
    (f : ¬ (graph M b).Adj x y) : first M H L = 7 - c ∧ first M L H = c := by
  have h := u.atEnd
  have l := v.atEnd
  rw [hx] at h
  rw [ly] at l
  have ne : side x ≠ side y := by unfold Blue at t; omega
  have n : ¬ JointRed M H L := fun e ↦ f ((u.adjacency v k ne).mpr e)
  exact ⟨PathTests.missing l n, PathTests.missing h fun e ↦ n e.symm⟩

theorem same [Nonempty X] (k : Blue b) (u : represents x H) (v : represents x A)
    (s : side x = c) : first M H A = c := by
  subst c
  have t := side_blue k x
  exact PathTests.missing v.atEnd fun e ↦ jointRed_iff.mp e
    (comparable_neighbours t (jointSeparation M t) u.atEnd v.atEnd (u.same v).subset)

theorem nearby (k : Blue b) (a : Tip x y) (f : (graph M b).Adj y z)
    (u : represents x H) (v : represents y L) (g : represents z A) (s : side x = c) :
    first M H A = c ∧ first M A H = c := by
  subst c
  have t := side_blue k x
  have h := u.neighbour v k a.1
  have l := v.neighbour g k f
  rw [opposite k a.1] at l
  exact (u.leaf k a.2.1).sameSide t u.atEnd h.1 (by rw [← bd t]; exact l.1) h.2 l.2

theorem replace (k : Blue b) (a : Tip x y) (u : represents x H) (v : represents y L)
    (s : side x = c) (l : AtEnd M (7 - c) B) (e : JointRed M H B) :
    represents y B := by
  subst c
  have t := (u.leaf k a.2.1) B ⟨l,e⟩ L (u.neighbour v k a.1)
  have eq := opposite k a.1
  have sideB : AtEnd M (side y) B := by rwa [eq]
  have ne : neighbours M (side y) B = neighbours M (side y) L := by rwa [eq]
  cases y <;> exact ⟨sideB,ne.trans v.2⟩

theorem marked [Nonempty X] (k : Blue b) (a : Tip x y) (u : represents x H)
    (v : represents y L) (g : represents x A) (m : represents y B) (s : side x = c)
    (f : Escapes W) (hw : first M H W = c) (lw : first M L W = 7 - c) :
    first M A W = c ∧ first M B W = 7 - c := by
  subst c
  have t := side_blue k x
  have leaf := g.leaf k a.2.1
  have comp (Y) (l : Y ∈ neighbours M (7 - side x) L) :
      neighbours M (side x) Y ⊆ neighbours M (side x) H ∨
      neighbours M (side x) H ⊆ neighbours M (side x) Y := by
    right
    intro Q q
    have j : Y ∈ neighbours M (7 - side x) Q := by
      rw [u.leaf k a.2.1 Q q L (u.neighbour v k a.1)]
      exact l
    exact ⟨q.1,j.2.symm⟩
  have h := leaf_separator t (jointSeparation M t) g.atEnd u.atEnd leaf
    (g.neighbour v k a.1) (g.same u).subset comp f hw lw
  exact ⟨h.1,h.2 B (g.neighbour m k a.1)⟩

theorem force (r : Red d) (j : Joint M H L d) (q : Joint M H B (3 - d))
    (u : Red (first M P H)) (v : Red (first M P L)) (w : Red (first M P B)) : False := by
  have h := (red_cycle u r v (j.before P)).1
  have l := (red_cycle u (rr r) w (q.before P)).1
  unfold Red at r
  omega

theorem avoid (k : Blue c) (r : Red d) (s : Separates M H L W c)
    (a : AtEnd M c A) (l : AtEnd M (7 - c) B)
    (aw : first M A W = c) (bw : first M B W = 7 - c)
    (j : Joint M H L d) (p : Joint M A L (3 - d)) (q : Joint M H B (3 - d))
    (P : Ultrafilter X) (u : Red (first M P H)) (v : Red (first M P L)) : False := by
  rcases mark_cases M P k s.free with z|z|z
  · have m := (s.arch k).window k
    have h : first M P W ≠ first M P H := fun e ↦ Rules.neqB k
      (s.left.symm.trans (m.mark k z s.hi rfl e.symm))
    have t := (red_cycle u r v (j.before P)).2
    have e : first M P L = first M P W := by unfold Red at u z; omega
    exact Rules.neqB (br k) (s.right.symm.trans ((m.flip k).mark (br k) z s.lo rfl e))
  · exact force r j q u v (opposite_marks (br k) l (P := P) (by rwa [bd k]) bw)
  have m := p.revRed (rr r)
  have n := j.revRed r
  exact force (rr r) n m v u (opposite_marks k a z aw)

theorem prohibit {d e : ℕ} (r : Red d) (s : Red e)
    (n : Red (first M P H) → Red (first M P L) → False)
    (u : first M P H = d) (v : first M P L = e) : False :=
  n (u.symm ▸ r) (v.symm ▸ s)


theorem square [Nonempty X] (k : Blue b) (r : Red d) (a : Tip x y ∨ Tip y x) :
    ∃ H L A B, represents x H ∧ represents y L ∧ represents x A ∧ represents y B ∧
      Joint M H L d ∧ Joint M A L (3 - d) ∧ Joint M A B d ∧ Joint M H B (3 - d) := by
  rcases a with t|t
  · exact t.square k r
  obtain ⟨L,A,B,H,l,u,v,h,j,m,n,p⟩ := t.square k r
  have p' := p.revRed (rr r)
  have m' := m.revRed (rr r)
  rw [rd r] at p' m'
  exact ⟨H,L,A,B,h,l,u,v,p',j.revRed r,m',n.revRed r⟩

theorem markedBoth [Nonempty X] (k : Blue b) (a : Tip x y ∨ Tip y x) (u : represents x H)
    (v : represents y L) (g : represents x A) (m : represents y B) (s : side x = c)
    (t : Blue c) (f : Separates M H L W c) : first M A W = c ∧ first M B W = 7 - c := by
  rcases a with e|e
  · exact marked k e u v g m s f.free f.left f.right
  have h := marked k e v u m g ((opposite k e.1.symm).trans (congrArg (7 - ·) s))
    f.free f.right (f.left.trans (bd t).symm)
  rw [bd t] at h
  exact h.symm

theorem carry (a : Fixed x y d) (u : represents x H) (v : represents y L) :
    first M H L = d := a _ _ u v _ (separate M H L)

theorem agree {M : code.Rep X} {A B C D : Ultrafilter X} (q : first M A B = d)
    (p : first M C D = d) (z : first M A B = e) (n : first M C D ≠ e) : False :=
  n (p.trans (q.symm.trans z))

theorem turn (r : Red d) (_ : Red e) {C D : Ultrafilter X} (q : first M H L = 3 - d)
    (p : first M C D = d) (z : first M H L = e) (n : first M C D ≠ 3 - e) : False :=
  n (p.trans ((rd r).symm.trans (congrArg (3 - ·) (q.symm.trans z))))

theorem turnBack (r : Red d) (s : Red e) {C D : Ultrafilter X} (q : first M H L = 3 - d)
    (p : first M C D = d) (z : first M H L = 3 - e) (n : first M C D ≠ e) : False :=
  turn r (rr s) q p z (by rwa [rd s])

theorem avoidOther (k : Blue c) (r : Red d) (s : Separates M H L W c)
    (a : AtEnd M c A) (l : AtEnd M (7 - c) B)
    (aw : first M A W = c) (bw : first M B W = 7 - c)
    (j : Joint M H L (3 - d)) (p : Joint M A L d) (q : Joint M H B d)
    (P : Ultrafilter X) (u : Red (first M P H)) (v : Red (first M P L)) : False :=
  avoid k (rr r) s a l aw bw j (by rwa [rd r]) (by rwa [rd r]) P u v

theorem reorient (l : AtEnd M c H) (m : AtEnd M (7 - c) L)
    (f : Escapes W) (a : first M H W = c) (z : first M L W = 7 - c) :
    Separates M H L W c := by
  exact ⟨l,m,f,a,z⟩

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph.TwoTrees
