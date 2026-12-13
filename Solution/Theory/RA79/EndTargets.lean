/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndTest

/-! # Directions between parts at the ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.Diagram
open Deletion
variable {X : Type*} {M : code.Rep X}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : EndSetup M)
  (G : Diagram M) {I Q J H K : Vertex M}

include free fin in
private theorem commonEdge (i : I.EndAt 4) (q : Q.EndAt 4)
    (qi : ¬ Q.Adj I) (k : K.EndAt 4) (ik : I.Adj K) : Q.Adj K := by
  by_contra n
  exact independentOutside free fin (show Blue 3 from .inl rfl) q i k
    (fun e ↦ qi (e.symm free)) (fun e ↦ n (e.symm free)) ik

include free fin in
theorem otherParts (i : I.EndAt 4) :
    ∃ A B : Vertex M, A.EndAt 4 ∧ B.EndAt 4 ∧ I.Adj A ∧ I.Adj B ∧ A.Adj B := by
  obtain ⟨x,_⟩ := I.property ∅
  let : Nonempty X := ⟨x⟩
  obtain ⟨A,B,C,a,b,c,ab,bc,ca⟩ := threeParts free fin (show Blue 4 from .inr rfl)
  by_cases ia : I.Adj A
  · by_cases ib : I.Adj B
    · exact ⟨A,B,a,b,ia,ib,ab⟩
    exact ⟨C,A,c,a,commonEdge free fin b i ib c bc,ia,ca⟩
  exact ⟨B,C,b,c,commonEdge free fin a i ia b ab,
    commonEdge free fin a i ia c (ca.symm free),bc⟩

include free fin in
/-- The two remaining low parts use two distinct high target parts.
Incoming arrows can instead be compared directly from the high end. -/
theorem sameTargets (i : I.EndAt 4) (q : Q.EndAt 4) (j : J.EndAt 3) (h : H.EndAt 3)
    (qi : ¬ Q.Adj I) (ij : I.Adj J) (qh : Q.Adj H)
    (eq : G.arrow I J ↔ G.arrow Q H) : ¬ H.Adj J := by
  intro hj
  by_cases u : G.arrow I J
  · have blue : Blue 3 := .inl rfl
    obtain ⟨A,B,a,b,ia,ib,ab⟩ := otherParts free fin i
    obtain ⟨P,p,ap,v⟩ := G.outgoing free fin blue a
    obtain ⟨R,r,br',w⟩ := G.outgoing free fin blue b
    have jp := G.differentTargets free fin blue i a j p ia ij ap u v
    have jr := G.differentTargets free fin blue i b j r ib ij br' u w
    have hp := G.differentTargets free fin blue q a h p
      (commonEdge free fin i q qi a ia) qh ap (eq.mp u) v
    have hr := G.differentTargets free fin blue q b h r
      (commonEdge free fin i q qi b ib) qh br' (eq.mp u) w
    have pr := G.differentTargets free fin blue a b p r ab ap br' v w
    have s := G.cycSign hj hp jp
    have t := G.cycSign hj hr jr
    have z := G.cycSign hp hr pr
    clear * - s t z
    tauto
  exact qi (G.differentTargets free fin (show Blue 4 from .inr rfl) h j q i hj
    (qh.symm free) (ij.symm free) ((G.reverse (qh.symm free)).mpr (mt eq.mpr u))
    ((G.reverse (ij.symm free)).mpr u))

include free fin in
theorem sameSource (i : I.EndAt 4) (q : Q.EndAt 4) (k : K.EndAt 4)
    (qi : ¬ Q.Adj I) (ik : I.Adj K) (qk : Q.Adj K) : G.arrow I K ↔ G.arrow Q K := by
  obtain ⟨A,B,a,b,ia,ib,ab⟩ := otherParts free fin i
  have third : ∃ P : Vertex M, P.EndAt 4 ∧ I.Adj P ∧ K.Adj P := by
    by_cases ka : K.Adj A
    · exact ⟨A,a,ia,ka⟩
    exact ⟨B,b,ib,commonEdge free fin a k ka b ab⟩
  obtain ⟨P,p,ip,kp⟩ := third
  have s := G.cycSign (ik.symm free) kp ip
  have t := G.cycSign (qk.symm free) kp (commonEdge free fin i q qi p ip)
  exact (G.reverse ik).trans ((not_congr (s.trans t.symm)).trans (G.reverse qk).symm)

end RACatalog.S0N2.RA79.PageCover.Vertex.Diagram
