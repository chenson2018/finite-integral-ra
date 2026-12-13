/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnGraph

/-! # Each end induces a complete multipartite graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I P J U V : Vertex M} {b : ℕ}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : EndSetup M)

include free in
private theorem finiteLink (A : Vertex M) :
    ∃ P : Vertex M → Prop, ∀ i j, A.Adj i → A.Adj j → i.Adj j → (P i ↔ ¬ P j) := by
  obtain ⟨G⟩ := diagram free A
  exact ⟨G.arrow A,fun _ _ ↦ G.cycSign⟩

include free fin in
/-- Four returns along the edges of a triangle give a walk of length
three in any neighbourhood missing the triangle. An edge to a vertex
meeting the two ends of this walk would close an odd walk. -/
theorem fourMiddles (blue : Blue b) (i : I.EndAt (7 - b)) (p : P.EndAt b)
    (j : J.EndAt b) (ip : I.Adj P) (ij : I.Adj J) (pj : P.Adj J)
    (v : V.EndAt (7 - b)) (vi : ¬ V.Adj I) (ui : ¬ U.Adj I) (uv : U.Adj V) :
    U.Adj P ∨ U.Adj J := by
  by_contra! miss
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨A,a⟩ := middleAt free fin blue i j ij
  obtain ⟨B,l⟩ := middleAt free fin (br blue) p' i (ip.symm free)
  obtain ⟨C,c⟩ := middleAt free fin (br blue) j' i (ij.symm free)
  obtain ⟨D,d⟩ := middleAt free fin blue i p ip
  have ua := a.covers free ui miss.2
  have ub := l.covers free miss.1 ui
  have uc := c.covers free miss.2 ui
  have ud := d.covers free ui miss.1
  have bi := (l.disjoint free l).1
  have ci := (c.disjoint free c).1
  have bj : ¬ B.Adj J := fun h ↦ l.misses free (pj.symm free) (ij.symm free) (h.symm free)
  have cp : ¬ C.Adj P := fun h ↦ c.misses free pj (ip.symm free) (h.symm free)
  obtain ⟨F,f⟩ := finiteLink free U
  have t := f B A ub ua (a.covers free bi bj)
  have r := f B C ub uc (c.covers free bj bi)
  have s := f C D uc ud (d.covers free ci cp)
  have m := f V A uv ua (a.sameEnd free blue v vi)
  have n := f V D uv ud (d.sameEnd free blue v vi)
  clear * - t r s m n
  tauto

include free fin in
/-- Let I and U be low and nonadjacent, and J a common high neighbour.
If U has an edge to another low non-neighbour of I, compare its direction
with that to the other vertex of a high triangle at U. -/
private theorem sharedEnd (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (v : V.EndAt (7 - b)) (j : J.EndAt b) (ij : I.Adj J) (uj : U.Adj J)
    (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) (uv : U.Adj V) : False := by
  obtain ⟨G⟩ := diagram free I
  obtain ⟨P,p,ip,jp⟩ := triangle free fin blue i j ij
  obtain ⟨H,h,uh,jh⟩ := triangle free fin blue u j uj
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have eq := G.opposite free fin (br blue) j' u i (uj.symm free) (ij.symm free) ui
  have t := G.cycSign (uj.symm free) jh uh
  have s := G.cycSign (ij.symm free) jp ip
  have hp : ¬ H.Adj P := by
    intro e
    have k := G.cycSign jh jp e
    clear * - k s t eq
    tauto
  obtain ⟨A,a⟩ := middleAt free fin blue i j ij
  obtain ⟨B,l⟩ := middleAt free fin blue i p ip
  have va := a.sameEnd free blue v vi
  have ua := a.sameEnd free blue u ui
  have vb := l.sameEnd free blue v vi
  have ub := l.sameEnd free blue u ui
  have dir := G.transfer a uj ua va uv uh (jh.symm free)
  have opp := G.cycSign uj uh jh
  have hi : ¬ H.Adj I := by
    intro e
    obtain ⟨C,c⟩ := middleAt free fin blue i h (e.symm free)
    have r := G.transfer c uh (c.sameEnd free blue u ui)
      (c.sameEnd free blue v vi) uv uj jh
    clear * - dir opp r
    tauto
  have hb := l.covers free hi hp
  have r := G.cycSign uv ub vb
  have q := G.cycSign uh ub hb
  clear * - dir opp r q
  tauto

include free fin in
/-- At either end, two non-neighbours of the same vertex cannot be adjacent. -/
theorem independentOutside (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (v : V.EndAt (7 - b)) (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) : ¬ U.Adj V := by
  intro uv
  obtain ⟨P,J,p,j,ip,ij,pj⟩ := pair free fin blue i
  rcases fourMiddles free fin blue i p j ip ij pj v vi ui uv with m|m
  · exact sharedEnd free fin blue i u v p ip m ui vi uv
  exact sharedEnd free fin blue i u v j ij m ui vi uv

include free fin in
/-- The classes of nonadjacency can be labelled by three colours.
Both the adjacency and nonadjacency assertions hold for all end types. -/
theorem parts (blue : Blue b) (i : I.EndAt (7 - b)) :
    ∃ k : Vertex M → Fin 3, (∃ P J, P.EndAt b ∧ J.EndAt b ∧ k P ≠ k J) ∧
      ∀ U V, U.EndAt b → V.EndAt b → (U.Adj V ↔ k U ≠ k V) := by
  classical
  obtain ⟨P,J,p,j,_,_,pj⟩ := pair free fin blue i
  have outside {A B C : Vertex M} (a : A.EndAt b) (l : B.EndAt b) (d : C.EndAt b)
      (n : ¬ B.Adj A) (m : ¬ C.Adj A) : ¬ B.Adj C :=
    independentOutside free fin (br blue) (by rwa [bd blue] : A.EndAt (7 - (7 - b)))
      (by rwa [bd blue] : B.EndAt (7 - (7 - b))) (by rwa [bd blue] : C.EndAt (7 - (7 - b))) n m
  let k (A : Vertex M) : Fin 3 := if ¬ A.Adj P then 0 else if ¬ A.Adj J then 1 else 2
  refine ⟨k,⟨P,J,p,j,by simp [k,irreflexive free P,irreflexive free J,pj.symm free]⟩,
    fun U V u v ↦ ?_⟩
  constructor
  · intro e same
    by_cases s : U.Adj P <;> by_cases t : U.Adj J <;> by_cases w : V.Adj P <;>
      by_cases z : V.Adj J <;> simp only [k,s,t,w,z,not_true_eq_false,not_false_eq_true,
        ite_true,ite_false] at same <;> try contradiction
    all_goals
      try first | exact outside p u v s w e | exact outside j u v t z e
    obtain ⟨F,f⟩ := finiteLink free P
    have a := f J U pj (Adj.symm free s) (Adj.symm free t)
    have c := f J V pj (Adj.symm free w) (Adj.symm free z)
    have d := f U V (Adj.symm free s) (Adj.symm free w) e
    clear * - a c d
    tauto
  intro ne
  by_contra n
  have eq (W : Vertex M) (h : W.EndAt b) : U.Adj W ↔ V.Adj W := by
    have m : ¬ V.Adj U := fun e ↦ n (e.symm free)
    exact ⟨fun r ↦ by_contra fun q ↦ outside v u h n (fun e ↦ q (e.symm free)) r,
      fun r ↦ by_contra fun q ↦ outside u v h m (fun e ↦ q (e.symm free)) r⟩
  exact ne (by simp only [k,eq P p,eq J j])

end RACatalog.S0N2.RA79.PageCover.Vertex
