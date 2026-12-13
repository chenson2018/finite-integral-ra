/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SixContacts
public import Solution.Theory.RA79.InsideArrow

/-! # Simultaneous red pairs respect the common numbering -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B E : Vertex M} {b d : ℕ}
  {G : Diagram M} {k : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (links : LinkedEnds M)

include free links in
/-- In two colours a simultaneous pair has the same target colour
as a real mixed edge of the same sign from the same source. -/
theorem TwoColours.joint {P : Vertex M} (c : TwoColours M b k) (blue : Blue b)
    (a : A.EndAt (7 - b)) (l : B.EndAt b) (p : P.EndAt b)
    (ap : A.Adj P) (j : JointEdge A B b (G.label A P)) : k B = k P := by
  have r := (G.red _ _).mp ap
  have u : Arc G (G.arrow A P) A P := ⟨ap,Iff.rfl⟩
  obtain ⟨K,t,ka⟩ := (links.arcs free G (G.arrow A P) blue a).2
  have kp := ka.chord free u blue t a p
  have kb : K.Adj B := by
    by_cases ab : A.Adj B
    · have e := j.sign free blue a l r ab G
      have v : Arc G (G.arrow A P) A B := ⟨ab,by unfold Diagram.arrow; rw [e]⟩
      exact ka.chord free v blue t a l
    obtain ⟨E,m⟩ := j.bridge free blue r ab
    exact (m.chord free blue a t ka.edge G (G.labels ka.edge ap ka.sign)).1.symm free
  have x := c.1.2.1 _ _ t p kp
  have y := c.1.2.1 _ _ t l kb
  have z := c.1.2.2.2 c.2
  have x' := z _ p
  have y' := z _ l
  have z' := z _ t
  omega

include free links in
/-- Equal colours on a missed pair would force the first endpoint
to be active and the second inactive. Reversal will exclude this. -/
private theorem Bridge.equalColours (m : Bridge A B E b d) (n : EndNumbering G k)
    (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b) (r : Red d)
    (e : k B = k A) : A.Active b ∧ ¬ B.Active (7 - b) := by
  obtain ⟨⟨D,t,ad⟩,K,u,ka⟩ := links.arcs free G (d = 1) blue a
  have kd := ka.chord free ad blue u a t
  have same : G.label K A = d := by
    have g := (G.red _ _).mp ka.edge
    have h := ka.sign
    unfold Diagram.arrow at h
    unfold Red at g r
    omega
  obtain ⟨bk,w⟩ := m.chord free blue a u ka.edge G same
  have c := n.colours _ blue
  have ne : k B ≠ k D := by
    rw [e]
    have h := n.direction free (a.either (br blue)) (t.either blue) ad
    have no : ∀ x : Fin 3, x ≠ x + 1 := by decide
    intro eq
    rw [eq] at h
    by_cases z : d = 1
    · exact no _ (h.1 z)
    exact no _ (h.2 z)
  have miss : ¬ B.Adj D := by
    intro bd'
    have back : Arc G (d = 1) B K := by
      refine ⟨bk,?_⟩
      rcases r with rfl|rfl
      · exact iff_of_true (w.reverseArrow free G bd' kd) rfl
      exact iff_of_false (fun h ↦ (G.reverse bk).mp h (w.arrow free G bd' kd)) (by decide)
    have h := n.direction free (l.either blue) (u.either blue) back
    have g := n.direction free (u.either blue) (a.either (br blue)) ka
    rw [e] at h
    have no : ∀ x y : Fin 3, x = y + 1 → y = x + 1 → False := by decide
    by_cases z : d = 1
    · exact no _ _ (h.1 z) (g.1 z)
    exact no _ _ (h.2 z) (g.2 z)
  refine ⟨?_,fun active ↦ miss (c.2.2.1 _ _ l t active ne)⟩
  rcases oneMid free blue a t ad.edge with ⟨_,v⟩|⟨_,v⟩
  · exact ⟨_,_,t,v⟩
  exact (miss ((c.2.2.1 _ _ t l ⟨_,_,a,v⟩ ne.symm).symm free)).elim

include free links in
theorem Bridge.differentColours (m : Bridge A B E b d) (n : EndNumbering G k)
    (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b) (r : Red d) :
    k B ≠ k A := by
  intro e
  have l' : B.EndAt (7 - (7 - b)) := by rwa [bd blue]
  exact (m.equalColours free links n blue a l r e).2
    ((m.flip free blue r).equalColours free links n (br blue) l' a (rr r) e.symm).1

include free links in
/-- Even when the limiting endpoints miss, an arrow between
simultaneous representatives advances by one modulo three. -/
theorem EndNumbering.joint (n : EndNumbering G k) (blue : Blue b)
    (a : A.EndAt (7 - b)) (l : B.EndAt b) (j : JointEdge A B b 1) :
    k B = k A + 1 := by
  by_cases ab : A.Adj B
  · exact n.advance _ _ (a.either (br blue)) (l.either blue)
      ⟨ab,iff_true_intro (j.sign free blue a l (.inl rfl) ab G)⟩
  obtain ⟨E,m⟩ := j.bridge free blue (.inl rfl) ab
  have ne := m.differentColours free links n blue a l (.inl rfl)
  obtain ⟨K,u,ka⟩ := (links.arcs free G True blue a).2
  have bk := (m.chord free blue a u ka.edge G (ka.sign.mpr trivial)).1
  have diff := (n.colours _ blue).2.1 _ _ l u bk
  have eq := n.advance _ _ (u.either blue) (a.either (br blue)) ka
  exact (by decide : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y = z + 1 → x = y + 1)
    _ _ _ ne diff eq

end RACatalog.S0N2.RA79.PageCover.Vertex
