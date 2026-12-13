/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathMatching
public import Solution.Theory.RA79.PathWidth
public import Mathlib.Data.Set.Card

/-!
# Degree at most three in the absence of a chordless six-cycle

With four distinct neighbours, two are comparable by the width bound.
The other two must be incomparable by the matching bound. Width then
forces each vertex of the first pair to be comparable to one of the
remaining vertices. If they choose the same one this gives a chain of
three. If they choose different ones this gives a matching.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}
  {i j m n : Vertex M b} {l : Vertex M (7 - b)}

private def related (i j : Vertex M b) := i.val ⊆ j.val ∨ j.val ⊆ i.val

private theorem strict (ij : i ≠ j) (t : related i j) :
    i.val ⊂ j.val ∨ j.val ⊂ i.val := by
  rcases t with a|a
  · exact Or.inl ⟨a,fun r ↦ ij (Subtype.ext (Set.Subset.antisymm a r))⟩
  exact Or.inr ⟨a,fun r ↦ ij (Subtype.ext (Set.Subset.antisymm r a))⟩

private theorem triangle (k : Blue b) (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m)
    (a : related i j) (c : related i m) (d : related j m) : False := by
  rcases strict ij a with u|u <;> rcases strict im c with v|v <;> rcases strict jm d with w|w
  all_goals first
    | exact vertex_height k u v
    | exact vertex_height k u w
    | exact vertex_height k v u
    | exact vertex_height k v w
    | exact vertex_height k w u
    | exact vertex_height k w v

private theorem disjoint (k : Blue b)
    (a : adj i l) (c : adj j l) (d : adj m l) (e : adj n l)
    (ij : i ≠ j) (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n) (mn : m ≠ n)
    (p : related i j) (q : related m n) : False := by
  rcases strict ij p with u|u <;> rcases strict mn q with v|v
  · exact (vertex_inclusions k a d u v).elim im jn
  · exact (vertex_inclusions k a e u v).elim in' jm
  · exact (vertex_inclusions k c d u v).elim jm in'
  exact (vertex_inclusions k c e u v).elim jn im

private theorem noPair (k : Blue b) (no : ¬ HasSix M b)
    (a : adj i l) (c : adj j l) (d : adj m l) (e : adj n l)
    (ij : i ≠ j) (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n) (mn : m ≠ n)
    (p : related i j) : False := by
  have q := disjoint k a c d e ij im in' jm jn mn p
  rcases vertex_width k no a d e with u|u|u <;> try exact q u
  · rcases vertex_width k no c d e with v|v|v
    · exact triangle k ij im jm p u v
    · exact disjoint k a d c e im ij in' jm.symm mn jn u v
    exact q v
  rcases vertex_width k no c d e with v|v|v
  · exact disjoint k a e c d in' ij im jn.symm mn.symm jm u v
  · exact triangle k ij in' jn p u v
  exact q v

theorem no_four_neighbours (k : Blue b) (no : ¬ HasSix M b)
    (a : adj i l) (c : adj j l) (d : adj m l) (e : adj n l)
    (ij : i ≠ j) (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n) (mn : m ≠ n) : False := by
  rcases vertex_width k no a c d with u|u|u
  · exact noPair k no a c d e ij im in' jm jn mn u
  · exact noPair k no a d c e im ij in' jm.symm mn jn u
  exact noPair k no c d a e jm ij.symm jn im.symm mn in' u

theorem vertex_degree (k : Blue b) (no : ¬ HasSix M b) (l : Vertex M (7 - b)) :
    {i : Vertex M b | adj i l}.ncard ≤ 3 := by
  classical
  obtain ⟨L,p⟩ := inhabited l
  have : Nonempty X := ⟨(read M L L).exists.choose⟩
  have : Finite (Vertex M b) := finite k (jointSeparation M k)
  rw [Set.ncard_eq_toFinset_card]
  by_contra! bad
  obtain ⟨i,a,j,c,m,d,n,e,ij,im,in',jm,jn,mn⟩ := Finset.three_lt_card.mp bad
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at a c d e
  exact no_four_neighbours k no a c d e ij im in' jm jn mn

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
