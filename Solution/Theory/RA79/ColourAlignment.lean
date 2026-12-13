/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActiveColours

/-! # Two mixed steps from a fixed colour -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J K P Q R : Vertex M} {b : ℕ}
  {G : Diagram M} {s : Prop} {f : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
private theorem crossedPaths (ki : Arc G s K I) (rp : Arc G s R P)
    (kp : K.Adj P) (ri : R.Adj I) : ¬ K.Adj R := by
  intro kr
  exact (ki.prev free (kr.symm free) ri).fork rp kp

include free in
private theorem mixedActivity (blue : Blue b)
    (i : I.EndAt b) (j : J.EndAt (7 - b)) (k : K.EndAt b)
    (p : P.EndAt b) (q : Q.EndAt (7 - b)) (r : R.EndAt b)
    (ij : Arc G s I J) (jk : Arc G s J K) (pq : Arc G s P Q) (qr : Arc G s Q R)
    (ai : I.Active (7 - b)) (np : ¬ P.Active (7 - b)) (ip : ¬ I.Adj P) :
    ¬ K.Adj R := by
  have aq : Q.Active b := by
    rcases oneMid free blue q p (pq.edge.symm free) with ⟨_,m⟩|⟨_,m⟩
    · exact ⟨_,_,p,m⟩
    exact (np ⟨_,_,q,m⟩).elim
  have jq : ¬ J.Adj Q := fun e ↦ ip (targetEdge free blue j q i p e
    (ij.flip (ij.edge.symm free)) (pq.flip (pq.edge.symm free)) (.inl ai))
  have k' : K.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have r' : R.EndAt (7 - (7 - b)) := by rwa [bd blue]
  exact fun kr ↦ jq (targetEdge free (br blue) k' r' j q kr
    (jk.flip (jk.edge.symm free)) (qr.flip (qr.edge.symm free)) (by rw [bd blue]; exact .inr aq))

include free in
theorem chordActive (blue : Blue b)
    (i : I.EndAt b) (j : J.EndAt (7 - b)) (k : K.EndAt b)
    (ij : Arc G s I J) (jk : Arc G s J K) (n : ¬ I.Active (7 - b)) : K.Active (7 - b) := by
  have i' : I.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have k' : K.EndAt (7 - (7 - b)) := by rwa [bd blue]
  rcases centreOnTriangle free (br blue) i' k' j ij.edge (jk.edge.symm free)
    (ij.chord free jk blue i j k) with h|h
  · obtain ⟨_,m⟩ := h.mid (br blue)
    exact (n ⟨_,_,j,m⟩).elim
  obtain ⟨_,m⟩ := h.mid (br blue)
  exact ⟨_,_,j,m⟩

include free in
/-- Walk two mixed steps from two starts of the same colour.
The endpoints cannot be adjacent, even if neither can centre a return. -/
theorem EndColours.twoSteps (c : EndColours M b f) (blue : Blue b)
    (i : I.EndAt b) (j : J.EndAt (7 - b)) (k : K.EndAt b)
    (p : P.EndAt b) (q : Q.EndAt (7 - b)) (r : R.EndAt b)
    (ij : Arc G s I J) (jk : Arc G s J K) (pq : Arc G s P Q) (qr : Arc G s Q R)
    (eq : f I = f P) : ¬ K.Adj R := by
  have ik := ij.chord free jk blue i j k
  have pr := pq.chord free qr blue p q r
  have ki := ij.prev free (ik.symm free) (jk.edge.symm free)
  have rp := pq.prev free (pr.symm free) (qr.edge.symm free)
  have ip : ¬ I.Adj P := fun h ↦ c.2.1 I P i p h eq
  have kp : f K ≠ f P := by rw [← eq]; exact (c.2.1 _ _ i k ik).symm
  have ri : f R ≠ f I := by rw [eq]; exact (c.2.1 _ _ p r pr).symm
  by_cases ai : I.Active (7 - b) <;> by_cases ap : P.Active (7 - b)
  · exact crossedPaths free ki rp (c.2.2.1 _ _ p k ap kp.symm |>.symm free)
      (c.2.2.1 _ _ i r ai ri.symm |>.symm free)
  · exact mixedActivity free blue i j k p q r ij jk pq qr ai ap ip
  · exact fun e ↦ mixedActivity free blue p q r i j k pq qr ij jk ap ai
      (fun h ↦ ip (h.symm free)) (e.symm free)
  have ak := chordActive free blue i j k ij jk ai
  have ar := chordActive free blue p q r pq qr ap
  exact crossedPaths free ki rp (c.2.2.1 _ _ k p ak kp) (c.2.2.1 _ _ r i ar ri)

end RACatalog.S0N2.RA79.PageCover.Vertex
