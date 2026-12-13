/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ForcedRows

/-! # Comparing middles over the same colour -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B I J K P Q : Vertex M} {b : ℕ}
  {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free finite in
/-- If B sees the entire colour of the centre I, it misses the middle.
Indeed the two signs from A to the opposite end also occur from A to
members of this colour. -/
theorem Mid.missesCommon (m : Mid I J A b) (blue : Blue b)
    (c : TwoColours M (7 - b) f) (i : I.EndAt (7 - b))
    (all : ∀ Q : Vertex M, Q.EndAt (7 - b) → f Q = f I → Q.Adj B) : ¬ A.Adj B := by
  intro ab
  obtain ⟨G⟩ := diagram free I
  obtain ⟨P,p,ap,e⟩ := m.signsAtLeafEnd free finite blue c i G (rr ((G.red _ _).mp ab))
  obtain ⟨Q,q,t,qp⟩ := c.source free finite blue i p
  have qa := m.sameEnd free blue q (fun u ↦ c.1.2.1 _ _ q i u t)
  have x := G.cycSign (qa.symm free) ab (all Q q t)
  have y := G.cycSign (qa.symm free) ap qp
  have z := (G.red _ _).mp ab
  have h := x.symm.trans y
  unfold Diagram.arrow at h
  unfold Red at z
  omega

include free finite in
theorem Mid.sameColour (m : Mid I J A b) (n : Mid Q P B b) (blue : Blue b)
    (c : TwoColours M (7 - b) f) (i : I.EndAt (7 - b)) (q : Q.EndAt (7 - b))
    (e : f Q = f I) : ¬ A.Adj B :=
  m.missesCommon free finite blue c i fun _ r t ↦
    n.sameEnd free blue r (fun u ↦ c.1.2.1 _ _ r q u (t.trans e.symm))

include free finite in
theorem Mid.missesActive (m : Mid I J A b) (blue : Blue b)
    (c : TwoColours M (7 - b) f) (i : I.EndAt (7 - b)) (k : K.EndAt (7 - b))
    (a : K.Active b) (ne : f K ≠ f I) : ¬ A.Adj K :=
  m.missesCommon free finite blue c i fun _ r t ↦
    (c.1.2.2.1 _ _ k r (by rwa [bd blue]) (by rwa [t])).symm free

include free in
/-- A test H can replace the first leaf if it misses that leaf and its middle. -/
theorem Mid.crossTest {H : Vertex M} (n : Mid Q P B b) (blue : Blue b)
    (u : Interpolates I J A b) (v : Interpolates Q P B b)
    (hj : ¬ H.Adj J) (ha : ¬ H.Adj A) (ip : ¬ I.Adj P) (qh : ¬ Q.Adj H)
    (ab : ¬ A.Adj B) : A.Adj P ∨ B.Adj H := by
  classical
  by_contra! bad
  obtain ⟨G⟩ := diagram free I
  obtain ⟨z,t,_,_⟩ := G.sample {I,J,A,Q,P,B,H}
  have j := t H (by simp)
  have p := t P (by simp)
  have miss {U V : Vertex M} {S : Set (Vertex M)} (h : Observes S U (z U))
      (mem : V ∈ S) (e : ¬ V.Adj U) : ¬ V.val (z U) :=
    fun w ↦ e (((h V mem).mp w).symm free)
  obtain ⟨E,e⟩ := A.property.contactTest free B.property
  obtain ⟨x,o,⟨jx,xp⟩,h⟩ := u (z H) (z P)
    (miss j (by simp) (fun e ↦ hj (e.symm free))) (miss j (by simp) (fun e ↦ ha (e.symm free)))
    (miss p (by simp) ip) (miss p (by simp) bad.1) E
  obtain ⟨y,_,⟨py,yj⟩,k⟩ := v (z P) (z H)
    (miss p (by simp) (irreflexive free P)) (miss p (by simp) (n.disjoint free n).1)
    (miss j (by simp) qh) (miss j (by simp) bad.2) {x}
  exact tri blue jx (step M blue xp py (mt (k x (by simp)).mpr (mt (e x o h).mp ab))) yj

include free in
/-- If the two leaves miss the opposite centres, one of them must
meet the other middle, or the middles must meet. -/
theorem Mid.crossContact (m : Mid I J A b) (n : Mid Q P B b) (blue : Blue b)
    (u : Interpolates I J A b) (v : Interpolates Q P B b)
    (ip : ¬ I.Adj P) (qj : ¬ Q.Adj J) (ab : ¬ A.Adj B) : A.Adj P ∨ B.Adj J :=
  n.crossTest free blue u v (irreflexive free J) (fun e ↦ (m.disjoint free m).1 (e.symm free))
    ip qj ab

end RACatalog.S0N2.RA79.PageCover.Vertex
