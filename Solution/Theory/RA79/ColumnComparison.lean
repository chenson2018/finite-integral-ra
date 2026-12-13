/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MiddleComparison

/-! # Uniform comparison across inclusion-minimal columns -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J P Q : Vertex M} {b : ℕ}
  {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free in
theorem forcedMiddle (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt b)
    (ij : I.Adj J) (n : ∀ A, ¬ Mid J I A (7 - b)) :
    ∃ A, Mid I J A b ∧ Interpolates I J A b := by
  obtain ⟨A,m,t,_⟩ := forcedInterpolation free (br blue)
    (by rwa [bd blue] : J.EndAt (7 - (7 - b))) i (ij.symm free) n
  rw [bd blue] at m t
  exact ⟨A,m,t⟩

include free finite in
/-- Compare any two contacts of the same source colour with different
target colours, if the other two contacts are absent and both centres
are forced at the source. -/
theorem compareForcedRows (blue : Blue b)
    (c : TwoColours M (7 - b) f) (d : EndColours M b g)
    (i : I.EndAt (7 - b)) (q : Q.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt b)
    (e : f Q = f I) (ne : g P ≠ g J) (ij : I.Adj J) (qp : Q.Adj P)
    (ip : ¬ I.Adj P) (qj : ¬ Q.Adj J)
    (n : ∀ A, ¬ Mid J I A (7 - b)) (l : ∀ B, ¬ Mid P Q B (7 - b)) :
    colourRow b g J Q ⊂ colourRow b g J I ∧ colourRow b g P I ⊂ colourRow b g P Q := by
  obtain ⟨A,m,u⟩ := forcedMiddle free blue i j ij n
  obtain ⟨B,t,v⟩ := forcedMiddle free blue q p qp l
  have no {H K : Vertex M} (a : ∀ D, ¬ Mid H K D (7 - b)) : ¬ CanCentre H K (7 - b) :=
    fun r ↦ by obtain ⟨_,z⟩ := r.mid (br blue); exact a _ z
  rcases m.crossContact free t blue u v ip qj (m.sameColour free finite t blue c i q e) with ap|bj
  · exact ⟨(m.shrinkRow free finite blue c.1 d i j p ne ap q e qp).2,
      (m.growRow free finite blue c.1 d i j (no n) p ne ap q e qp).2⟩
  exact ⟨(t.growRow free finite blue c.1 d q p (no l) j ne.symm bj i e.symm ij).2,
    (t.shrinkRow free finite blue c.1 d q p j ne.symm bj i e.symm ij).2⟩

include free finite in
/-- Any two minimal columns in opposite colours have disjoint supports
and their rows are strictly ordered in opposite directions. -/
theorem LeastRow.compareColumns (blue : Blue b)
    (c : TwoColours M (7 - b) f) (d : TwoColours M b g)
    (i : I.EndAt (7 - b)) (q : Q.EndAt (7 - b)) (j : J.EndAt b) (p : P.EndAt b)
    (e : f Q = f I) (ne : g P ≠ g J) (ij : I.Adj J) (qp : Q.Adj P)
    (minJ : LeastRow (7 - b) g f I J) (minP : LeastRow (7 - b) g f I P) :
    ¬ I.Adj P ∧ ¬ Q.Adj J ∧ colourRow b g J Q ⊂ colourRow b g J I ∧
      colourRow b g P I ⊂ colourRow b g P Q := by
  have d' : TwoColours M (7 - (7 - b)) g := by rwa [bd blue]
  have j' : J.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have x {R : Vertex M} (r : R.EndAt (7 - b)) (z : f R = f I) (rj : R.Adj J)
      (rp : R.Adj P) : False := by
    rcases centreOnTriangle free (br blue) j' p' r (rj.symm free) (rp.symm free)
      (d.1.link free finite blue r j p rj rp ne.symm) with k|k
    · obtain ⟨_,m⟩ := k.mid (br blue)
      exact minJ.noCentre free finite (br blue) d' c.1 j' r z m
    obtain ⟨_,m⟩ := k.mid (br blue)
    exact minP.noCentre free finite (br blue) d' c.1 p' r z m
  have ip := x i rfl ij
  have qj : ¬ Q.Adj J := fun h ↦ x q e h qp
  exact ⟨ip,qj,compareForcedRows free finite blue c d.1 i q j p e ne ij qp ip qj
    (fun _ ↦ minJ.noCentre free finite (br blue) d' c.1 j' i rfl)
    (fun _ ↦ minP.noCentre free finite (br blue) d' c.1 p' q e)⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
