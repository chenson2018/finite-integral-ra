/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HolePath

/-! # Uniform comparison of minimal rows for arbitrary end colourings -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B H I J P Q : Vertex M} {b : ℕ}
  {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free finite in
/-- Middles with centres of the same colour cannot meet. -/
theorem Mid.samePart (m : Mid I J A b) (n : Mid Q P B b) (blue : Blue b)
    (c : EndColours M (7 - b) f) (i : I.EndAt (7 - b)) (q : Q.EndAt (7 - b))
    (e : f Q = f I) (j : J.EndAt b) : ¬ A.Adj B := by
  intro ab
  obtain ⟨G⟩ := diagram free I
  obtain ⟨R,r,t,ar⟩ := m.insideReverse free finite G blue c i j
  have ra := m.sameEnd free blue r (fun z ↦ c.2.1 _ _ r i z t)
  have rb := n.sameEnd free blue r (fun z ↦ c.2.1 _ _ r q z (t.trans e.symm))
  have ib := n.sameEnd free blue i (fun z ↦ c.2.1 _ _ i q z e.symm)
  obtain ⟨D,_,id,jd⟩ := (triangleAtBoth free finite blue i j m.left).1
  have x := G.transfer m m.left m.right (ab.symm free) ib id (jd.symm free)
  have y := G.cycSign (ib.symm free) (ab.symm free) m.right
  have z := G.cycSign (rb.symm free) (ab.symm free) ra
  have eq := G.labels m.left rb (x.trans ((G.reverse ib).trans
    ((not_congr (y.trans z.symm)).trans (G.reverse rb).symm)))
  have h := (G.forceEdge free ra (ab.symm free) rb).fromLimit R.property
  rw [← eq] at h
  exact Inside.opposed free ar h ((G.red _ _).mp m.left)

include free finite in
/-- A middle at the centre would produce a strictly smaller row. -/
theorem LeastRow.noMiddle (minim : LeastRow b f g J I) (blue : Blue b)
    (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (h : H.EndAt b) (w : g H = g J) : ¬ Mid I H A b := by
  intro m
  obtain ⟨G⟩ := diagram free I
  obtain ⟨R,r,e,ar⟩ := m.insideReverse free finite G blue c i h
  have ra := m.sameEnd free blue r (fun z ↦ c.2.1 _ _ r i z e)
  have red := (G.red _ _).mp m.left
  have rh : ¬ R.Adj H := by
    intro u
    obtain ⟨D,_,rd,hd⟩ := (triangleAtBoth free finite blue r h u).1
    have x := G.colourAlignment free (linkedOfFinite free finite) blue c d i h r h m.left u e rfl
    have y := G.cycSign u rd hd
    have eq := G.labels m.left (rd.symm free) (x.trans (y.trans (G.reverse (rd.symm free)).symm))
    have a := G.internal free m.centre.cover u ra (rd.symm free) (hd.symm free)
    rw [← eq] at a
    exact Inside.opposed free ar a red
  refine minim R r e ⟨?_,fun sub ↦ rh (sub (show H ∈ colourRow b g J I from
    ⟨h,w,m.left⟩)).2.2⟩
  intro P ⟨p,t,rp⟩
  refine ⟨p,t,?_⟩
  by_contra ip
  have ph : ¬ P.Adj H := fun z ↦ d.2.1 _ _ p h z (t.trans w.symm)
  have pa := m.covers free (fun z ↦ ip (z.symm free)) ph
  have x := G.colourAlignment free (linkedOfFinite free finite) blue c d i h r p
    m.left rp e (t.trans w.symm)
  have a := (G.forceEdge free ra pa rp).fromLimit R.property
  rw [← G.labels m.left rp x] at a
  exact Inside.opposed free ar a red

include free finite in
/-- Compare any two contacts of the same source colour with different
target colours, if the other two contacts are absent and both centres
are forced at the source. -/
theorem compareForcedEnds (blue : Blue b)
    (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (q : Q.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt b)
    (e : f Q = f I) (ne : g P ≠ g J) (ij : I.Adj J) (qp : Q.Adj P)
    (ip : ¬ I.Adj P) (qj : ¬ Q.Adj J)
    (n : ∀ A, ¬ Mid J I A (7 - b)) (l : ∀ B, ¬ Mid P Q B (7 - b)) :
    colourRow b g J Q ⊂ colourRow b g J I ∧ colourRow b g P I ⊂ colourRow b g P Q := by
  obtain ⟨A,m,u⟩ := forcedMiddle free blue i j ij n
  obtain ⟨B,t,v⟩ := forcedMiddle free blue q p qp l
  have no {H K : Vertex M} (a : ∀ D, ¬ Mid H K D (7 - b)) : ¬ CanCentre H K (7 - b) :=
    fun r ↦ by obtain ⟨_,z⟩ := r.mid (br blue); exact a _ z
  rcases m.crossContact free t blue u v ip qj (m.samePart free finite t blue c i q e j) with ap|bj
  · exact ⟨(m.shrinkRow free finite blue c d i j p ne ap q e qp).2,
      (m.growRow free finite blue c d i j (no n) p ne ap q e qp).2⟩
  exact ⟨(t.growRow free finite blue c d q p (no l) j ne.symm bj i e.symm ij).2,
    (t.shrinkRow free finite blue c d q p j ne.symm bj i e.symm ij).2⟩

include free finite in
/-- Any two minimal columns of distinct colours have disjoint supports
and their rows are strictly ordered in opposite directions. -/
theorem LeastRow.compareEnds (blue : Blue b)
    (c : EndColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (q : Q.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt b)
    (e : f Q = f I) (ne : g P ≠ g J) (ij : I.Adj J) (qp : Q.Adj P)
    (minJ : LeastRow (7 - b) g f I J) (minP : LeastRow (7 - b) g f I P) :
    ¬ I.Adj P ∧ ¬ Q.Adj J ∧ colourRow b g J Q ⊂ colourRow b g J I ∧
      colourRow b g P I ⊂ colourRow b g P Q := by
  have d' : EndColours M (7 - (7 - b)) g := by rwa [bd blue]
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have x {R : Vertex M} (r : R.EndAt (7 - b)) (z : f R = f I) (rj : R.Adj J)
      (rp : R.Adj P) : False := by
    rcases centreOnTriangle free (br blue) j' p' r (rj.symm free) (rp.symm free)
      (d.link free finite blue r j p rj rp ne.symm) with k|k
    · obtain ⟨_,m⟩ := k.mid (br blue)
      exact minJ.noMiddle free finite (br blue) d' c j' r z m
    obtain ⟨_,m⟩ := k.mid (br blue)
    exact minP.noMiddle free finite (br blue) d' c p' r z m
  have ip := x i rfl ij
  have qj : ¬ Q.Adj J := fun h ↦ x q e h qp
  exact ⟨ip,qj,compareForcedEnds free finite blue c d i q j p e ne ij qp ip qj
    (fun _ ↦ minJ.noMiddle free finite (br blue) d' c j' i rfl)
    (fun _ ↦ minP.noMiddle free finite (br blue) d' c p' q e)⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
