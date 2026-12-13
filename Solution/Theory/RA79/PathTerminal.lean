/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathLiftLongest

/-!
# A square of joint comparisons on a terminal edge

Without a square, any finite set of probes in the second class
has a common target in the first class for a suitable fixed sign.
Passing to a limit gives a common target for the entire second class,
contradicting the availability of both signs in the first class.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {i : Vertex M b} {j : Vertex M (7 - b)}

private theorem Terminal.getSquare (a : Terminal i j) (k : Blue b) (r : Red d)
    (all : ∀ L ∈ probes j, ∃ H ∈ probes i, Joint M L H d) :
    ∃ H ∈ probes i, ∃ L ∈ probes j, ∃ K ∈ probes i, ∃ N ∈ probes j,
      Joint M H L d ∧ Joint M K L (3 - d) ∧ Joint M K N d ∧ Joint M H N (3 - d) := by
  classical
  obtain ⟨A,u⟩ := inhabited i
  have : Nonempty X := ⟨(read M A A).exists.choose⟩
  by_contra no
  have forced {H L} (h : H ∈ probes i) (l : L ∈ probes j) (g : Joint M H L (3 - d)) :
      first M H L = 3 - d := by
    have red := ((adj_iff k h l).mp a.1).redFirst k h.1 l.1
    have ne : first M H L ≠ d := fun t ↦
      no ⟨H,h,L,l,H,h,L,l,orderedJoint t,g,orderedJoint t,g⟩
    unfold Red at *
    omega
  have alt {H L} (h : H ∈ probes i) (l : L ∈ probes j) (ne : first M H L ≠ 3 - d) :
      Joint M H L d := by
    have red := ((adj_iff k h l).mp a.1).redFirst k h.1 l.1
    apply orderedJoint
    unfold Red at *
    omega
  have common (F : Finset (Ultrafilter X)) :
      ∃ H ∈ probes i, ∀ L ∈ F, L ∈ probes j → first M H L = 3 - d := by
    induction F using Finset.induction_on with
    | empty => exact ⟨A,u,by simp⟩
    | @insert L F _ ih =>
      obtain ⟨H,h,p⟩ := ih
      by_cases yes : L ∈ probes j → first M H L = 3 - d
      · refine ⟨H,h,fun Q q ↦ ?_⟩
        rcases Finset.mem_insert.mp q with rfl|z
        · exact yes
        exact p Q z
      push Not at yes
      obtain ⟨K,c,m⟩ := all L yes.1
      have g := m.revRed r
      refine ⟨K,c,fun Q q v ↦ ?_⟩
      rcases Finset.mem_insert.mp q with rfl|z
      · exact forced c v g
      by_contra bad
      exact no ⟨H,h,L,yes.1,K,c,Q,v,alt h yes.1 yes.2,g,alt c v bad,orderedJoint (p Q z v)⟩
  choose P h t using common
  let U := Ultrafilter.of (atTop : Filter (Finset (Ultrafilter X)))
  let H := U.bind P
  have hi : AtEnd M b H := fun F ↦
    (show ∀ᶠ G in U, ∀ᶠ x in P G, Extreme M F b x from Eventually.of_forall fun G ↦ (h G).1 F)
  have gen := generic_neighbours k (jointSeparation M k) hi
  have reg : ∀ᶠ x in H, hitsAcross M b x = i.val :=
    (show ∀ᶠ G in U, ∀ᶠ x in P G, hitsAcross M b x = i.val from
      Eventually.of_forall fun G ↦ (generic_neighbours k (jointSeparation M k) (h G).1).mono
        fun _ e ↦ e.trans (h G).2)
  obtain ⟨_,s,w⟩ := (gen.and reg).exists
  have mem : H ∈ probes i := ⟨hi,s.symm.trans w⟩
  obtain ⟨L,l,g⟩ := a.left k H mem d r
  have tail : ∀ᶠ F in U, ({L} : Finset (Ultrafilter X)) ≤ F :=
    (eventually_ge_atTop ({L} : Finset (Ultrafilter X))).filter_mono (Ultrafilter.of_le _)
  have e : ∀ᶠ x in H, ∀ᶠ y in L, M.L x y = 3 - d :=
    (show ∀ᶠ F in U, ∀ᶠ x in P F, ∀ᶠ y in L, M.L x y = 3 - d from
      tail.mono fun F v ↦ by rw [← t F L (v (by simp)) l]; exact read M _ _)
  obtain ⟨_,p,q⟩ := (e.and (read M H L)).exists
  obtain ⟨_,o,z⟩ := (p.and q).exists
  have u := orderedJoint (z.symm.trans o)
  exact no ⟨H,mem,L,l,H,mem,L,l,g,u,g,u⟩

theorem Terminal.square (a : Terminal i j) (k : Blue b) (r : Red d) :
    ∃ H ∈ probes i, ∃ L ∈ probes j, ∃ K ∈ probes i, ∃ N ∈ probes j,
      Joint M H L d ∧ Joint M K L (3 - d) ∧ Joint M K N d ∧ Joint M H N (3 - d) := by
  obtain ⟨A,_⟩ := inhabited i
  have : Nonempty X := ⟨(read M A A).exists.choose⟩
  obtain ⟨e,s,p⟩ := a.right k (jointSeparation M k)
  have labels : e = d ∨ e = 3 - d := by unfold Red at *; omega
  rcases labels with rfl|rfl
  · exact a.getSquare k r p
  obtain ⟨H,h,L,l,K,u,N,v,t,f,g,w⟩ := a.getSquare k s p
  rw [rd r] at f w
  exact ⟨K,u,L,l,H,h,N,v,f,t,w,g⟩

theorem Tip.square {x y : Node M b} (a : Tip x y) (k : Blue b) (r : Red d) :
    ∃ H L K N, represents x H ∧ represents y L ∧ represents x K ∧ represents y N ∧
      Joint M H L d ∧ Joint M K L (3 - d) ∧ Joint M K N d ∧ Joint M H N (3 - d) := by
  cases x <;> cases y
  · exact False.elim a.1
  · obtain ⟨H,h,L,l,K,u,N,v,g⟩ := (tipLeft a).square k r
    exact ⟨H,L,K,N,h,l,u,v,g⟩
  · rcases k with rfl|rfl <;>
      (obtain ⟨H,h,L,l,K,u,N,v,g⟩ := (tipRight a).square (br (b := _) (by unfold Blue; decide)) r
       exact ⟨H,L,K,N,h,l,u,v,g⟩)
  exact False.elim a.1

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
