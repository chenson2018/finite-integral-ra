/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BridgeFlip
public import Solution.Theory.RA79.BridgePath
public import Solution.Theory.RA79.InsideArrow

/-! # A chain of five simultaneous contacts cannot avoid mixed adjacency -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}
  {A B C D E H K L P Q R S T Z W : Vertex M} {G : Diagram M}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

private structure Dir (G : Diagram M) (A B : Vertex M) : Prop where
  adj : A.Adj B
  sign : G.arrow A B

include free in
private theorem Dir.next (h : Dir G A B) (bc : B.Adj C) (ac : A.Adj C) : Dir G B C :=
  ⟨bc,(G.stepArrow free h.adj bc ac h.sign).1⟩

include free in
private theorem Dir.last (h : Dir G A B) (bc : B.Adj C) (ac : A.Adj C) : Dir G C A :=
  ⟨ac.symm free,(G.stepArrow free h.adj bc ac h.sign).2⟩

private theorem Dir.against (h : Dir G A B) (k : Dir G B A) : False :=
  (G.reverse h.adj).mp h.sign k.sign

include free in
private theorem Dir.miss (h : Dir G A B) (k : Dir G C B) : ¬ A.Adj C :=
  fun ac ↦ (h.next free (k.adj.symm free) ac).against k

/-- Two consecutive bridges give two oriented triangles, and the
bend Z retains simultaneous edges B → Z and Z → P. -/
private structure Turn (G : Diagram M) (A B C P Q Z : Vertex M) : Prop where
  chord : Dir G C A
  mid : Dir G P Q
  out : Dir G Z C
  first : ∀ T : Vertex M, B.Adj T → Z.Adj T → B.Inside T 1 ∧ Z.Inside T 2
  second : ∀ T : Vertex M, Z.Adj T → P.Adj T → Z.Inside T 1 ∧ P.Inside T 2

include free in
private theorem turn (G : Diagram M) (blue : Blue b)
    (m : Bridge A B P b 1) (n : Bridge B C Q (7 - b) 1) :
    ∃ Z, Turn G A B C P Q Z := by
  have k := m.flip free blue (.inl rfl)
  obtain ⟨ac,_,_,pq⟩ := k.pair free n (.inr rfl)
  obtain ⟨Z,za,zc,_,_,_,i,f,g⟩ := k.bend free n (br blue) pq (.inr rfl)
  have az : Dir G A Z := ⟨za.symm free,i.arrow free G zc ac⟩
  have bp := m.second.adjacent
  have bq := n.first.adjacent
  have u : Dir G B P := ⟨bp,m.second.reverseArrow free G bq pq⟩
  exact ⟨Z,az.last free zc ac,u.next free pq bq,az.next free zc ac,f,g⟩

include free in
/-- The bend cannot see either of the next two vertices. The first
would force two opposed internal directions, the second a transitive
red triangle. -/
private theorem Turn.skip (blue : Blue b) (t : Turn G A B C P Q Z) (m : Bridge C D R b 1)
    (db : Dir G D B) (ec : Dir G E C) : ¬ Z.Adj D ∧ ¬ Z.Adj E := by
  refine ⟨fun zd ↦ ?_,t.out.miss free ec⟩
  have z := (t.first D (db.adj.symm free) zd).2
  have d := (m.flip free blue (.inl rfl)).common free (zd.symm free) (t.out.adj.symm free)
  exact Inside.opposed free z d (.inr rfl)

include free in
/-- The first bend misses the last end vertex too. If H misses B
then both of the first middles see H. -/
private theorem Turn.far (t : Turn G A B C P Q Z)
    (m : Bridge A B P 3 1) (n : Bridge B C Q 4 1)
    (db : Dir G D B) (hd : Dir G H D)
    (ah : ¬ A.Adj H) (ch : ¬ C.Adj H) : ¬ Z.Adj H := by
  intro zh
  by_cases bh : B.Adj H
  · have hb : Dir G H B := ⟨bh.symm free,(t.first H bh zh).1.arrow free G
      (db.adj.symm free) hd.adj⟩
    exact hb.against (hd.last free db.adj hb.adj)
  have hp := m.covers free (fun h ↦ ah (h.symm free)) (fun h ↦ bh (h.symm free))
  have hq := n.covers free (fun h ↦ bh (h.symm free)) (fun h ↦ ch (h.symm free))
  have ph : Dir G P H := ⟨hp.symm free,(t.second H zh (hp.symm free)).2.reverseArrow
    free G t.mid.adj hq⟩
  exact ph.against (t.mid.last free (hq.symm free) ph.adj)

include free in
/-- The fifth middle must see B or C. Otherwise it would complete
two triangles with incompatible directions on their common edge. -/
private theorem middleContact (n : Bridge B C Q 4 1) (o' : Bridge C D R 3 1)
    (p : Bridge D E S 4 1) (q : Bridge E H T 3 1)
    (qr : Dir G Q R) (rs : Dir G R S) (st : Dir G S T) : B.Adj T ∨ C.Adj T := by
  by_contra! miss
  have dt : ¬ T.Adj D := fun td ↦ p.noThree free (.inl rfl) td
    (q.first.adjacent.symm free) (st.adj.symm free)
  have tc : ¬ T.Adj C := fun h ↦ miss.2 (h.symm free)
  have tq := n.covers free (fun h ↦ miss.1 (h.symm free)) tc
  have tr := o'.covers free tc dt
  exact (qr.next free (tr.symm free) (tq.symm free)).against
    (rs.last free st.adj (tr.symm free))

include free in
/-- Along five successive simultaneous arrows, the first two bends
rule out both possible contacts of the last middle. -/
theorem noBridgeChain (m : Bridge A B P 3 1) (n : Bridge B C Q 4 1)
    (o' : Bridge C D R 3 1) (p : Bridge D E S 4 1) (q : Bridge E H T 3 1)
    (ah : ¬ A.Adj H) (ch : ¬ C.Adj H) : False := by
  obtain ⟨G⟩ := diagram free A
  obtain ⟨Z,t⟩ := turn free G (.inl rfl) m n
  obtain ⟨W,u⟩ := turn free G (.inr rfl) n o'
  obtain ⟨_,v⟩ := turn free G (.inl rfl) o' p
  obtain ⟨_,w⟩ := turn free G (.inr rfl) p q
  obtain ⟨zd,ze⟩ := t.skip free (.inl rfl) o' u.chord v.chord
  obtain ⟨we,wh⟩ := u.skip free (.inr rfl) p v.chord w.chord
  have zh := t.far free m n u.chord w.chord ah ch
  have zs := p.covers free zd ze
  have zt := q.covers free ze zh
  have wt := q.covers free we wh
  have tz := w.mid.next free (zt.symm free) (zs.symm free)
  rcases middleContact free n o' p q u.mid v.mid w.mid with bt|ct
  · exact tz.against ⟨zt,(t.first T bt zt).2.reverseArrow free G zs (w.mid.adj.symm free)⟩
  have ct' := tz.last free t.out.adj (ct.symm free)
  exact ct'.against ⟨ct.symm free,(u.first T ct wt).1.arrow free G
    (t.out.adj.symm free) tz.adj⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
