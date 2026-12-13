/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathProfileRules
public import Solution.Theory.RA79.IsolatedMarks

/-!
# The first two classes of a path

At a leaf and its neighbour no probe hits both classes. If the next
two steps exist, the ordered comparison from the second class to
the fourth has the sign from the third class to the second.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph.Tip
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d e : ℕ}
  {x y z w : Node M b} {P H L K Q S : Ultrafilter X}
  (a : Tip x y) (k : Blue b)
include a k

private theorem two (yz : (graph M b).Adj y z) (ne : x ≠ z)
    (h : represents x H) (l : represents y L) (g : represents z K) :
    AtEnd M (side x) K ∧ neighbours M (side x) H ⊂ neighbours M (side x) K ∧
      ∀ A ∈ neighbours M (7 - side x) L,
        neighbours M (side x) A = neighbours M (side x) H ∨
        neighbours M (side x) A = neighbours M (side x) K := by
  have t := side_blue k x
  have eq : side z = side x := by rw [opposite k yz,opposite k a.1,bd t]
  have sub : Subrow x z := fun v u ↦ (a.2.1 y v a.1 u) ▸ yz.symm
  have e := g.atEnd
  have incl := sub.inclusion k h g
  rw [eq] at e incl
  refine ⟨e,⟨incl,?_⟩,?_⟩
  · intro u
    have f := Set.Subset.antisymm incl u
    revert eq f
    cases x <;> cases z <;> intro eq f
    · exact ne (congrArg Sum.inl (Subtype.ext (h.2.symm.trans (f.trans g.2))))
    · exact Rules.neqB k eq.symm
    · exact Rules.neqB k eq
    exact ne (congrArg Sum.inr (Subtype.ext (h.2.symm.trans (f.trans g.2))))
  intro A p
  have hi := p.1
  rw [bd t] at hi
  obtain ⟨v,s,q⟩ := represents.of_end k t hi
  have edge : (graph M b).Adj y v := by
    apply (l.adjacency q k ?_).mpr p.2
    rw [s,opposite k a.1]
    exact (Rules.neqB t).symm
  by_cases ev : v = x
  · subst v
    exact .inl (q.same h)
  have f := a.2.2 _ _ edge yz ev ne.symm
  subst v
  exact .inr (by rw [← eq]; exact q.same g)

theorem no_hits (h : represents x H) (l : represents y L)
    (u : Red (first M P H)) (v : Red (first M P L)) : False := by
  have : Nonempty X := ⟨(read M H H).exists.choose⟩
  by_cases e : ∃ z, (graph M b).Adj y z ∧ x ≠ z
  · obtain ⟨z,edge,ne⟩ := e
    obtain ⟨K,g⟩ := represents.exists z
    obtain ⟨p,i,c⟩ := a.two k edge ne h l g
    have t := side_blue k x
    exact leaf_no_hits t (jointSeparation M t) h.atEnd p (h.leaf k a.2.1)
      (h.neighbour l k a.1) i c u v
  have g : IsLeaf y := by
    intro z w yz yw
    exact (not_not.mp fun n ↦ e ⟨_,yz,n⟩ : x = z).symm.trans
      (not_not.mp fun n ↦ e ⟨_,yw,n⟩)
  obtain ⟨edge,f,_⟩ := a
  cases x with
  | inl i =>
    cases y with
    | inl => exact edge.elim
    | inr j =>
      have t : Isolated i j := ⟨edge,fun _ p ↦ leafLeft.mp f _ _ p edge,
        fun _ p ↦ leafRight.mp g _ _ p edge⟩
      exact t.no_hits k h l u v
  | inr j =>
    cases y with
    | inr => exact edge.elim
    | inl i =>
      have t : Isolated i j := ⟨edge,fun _ p ↦ leafLeft.mp g _ _ p edge,
        fun _ p ↦ leafRight.mp f _ _ p edge⟩
      exact t.no_hits k l h v u

theorem no_occurs (r : Red d) (s : Red e)
    (u : Occurs P x d) (v : Occurs P y e) : False := by
  obtain ⟨_,⟨_,h,f⟩,_,l,g⟩ := (u.and v).exists
  exact a.no_hits k h l (f.symm ▸ r) (g.symm ▸ s)

theorem next_mark (yz : (graph M b).Adj y z) (zw : (graph M b).Adj z w)
    (ne : x ≠ z) (miss : ¬ (graph M b).Adj x w) (l : represents y L)
    (p : represents z K) (g : represents w Q) (s : Separates M K Q S (side x)) :
    first M L S = side x ∧ Red (first M L Q) ∧ first M L Q = first M K L := by
  have : Nonempty X := ⟨(read M K K).exists.choose⟩
  obtain ⟨H,h⟩ := represents.exists x
  obtain ⟨hi,sub,c⟩ := a.two k yz ne h l p
  have t := side_blue k x
  have eq : side z = side x := by rw [opposite k yz,opposite k a.1,bd t]
  have q := p.neighbour g k zw
  rw [eq] at q
  have nz : side x ≠ side w := by rw [opposite k zw,eq]; exact Rules.neqB t
  apply leaf_next t (jointSeparation M t) h.atEnd hi (h.leaf k a.2.1)
    (h.neighbour l k a.1) sub.1 _ q (fun e ↦ miss ((h.adjacency g k nz).mpr e.2))
    s.free s.left s.right
  intro A m
  exact (c A m).elim (fun e ↦ e.subset.trans sub.1) Eq.subset

theorem next (yz : (graph M b).Adj y z) (zw : (graph M b).Adj z w)
    (ne : x ≠ z) (miss : ¬ (graph M b).Adj x w) (f : Fixed z y d)
    (l : represents y L) (g : represents w Q) : first M L Q = d := by
  obtain ⟨K,p⟩ := represents.exists z
  have q := p.neighbour g k zw
  obtain ⟨S,s⟩ := q.2.separation (side_blue k z) p.atEnd q.1
  rw [show side z = side x by rw [opposite k yz,opposite k a.1,bd (side_blue k x)]] at s
  exact (a.next_mark k yz zw ne miss l p g s).2.2.trans (f _ _ p l _ (separate M K L))

theorem next_occurs (yz : (graph M b).Adj y z) (zw : (graph M b).Adj z w)
    (ne : x ≠ z) (miss : ¬ (graph M b).Adj x w) (f : Fixed z y d)
    {r t : ℕ} (u : Occurs P y r) (v : Occurs P w t) : code.cyc r d t = true := by
  obtain ⟨p,⟨L,l,i⟩,Q,g,j⟩ := (u.and v).exists
  have z := triangle M (pure p) L Q
  rwa [i,j,a.next k yz zw ne miss f l g] at z

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph.Tip
