/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.NoFourCycle

/-! # Numbering the colours along the directed six-cycle -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J K L P Q R : Vertex M} {b : ℕ}
  {G : Diagram M} {f g : Vertex M → Fin 3}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (links : LinkedEnds M)

include free links in
theorem MixedPath₂.six (t : MixedPath₂ G True b I K) (u : MixedPath₂ G True b K P)
    (v : MixedPath₂ G True b P R) (blue : Blue b)
    (c : EndColours M b f) (d : EndColours M (7 - b) g) (tri : TriangleAt M b) :
    f I ≠ f K ∧ f K ≠ f P ∧ f P ≠ f I ∧ f R = f I := by
  exact ((t.period free links u v blue c d).resolve_left (fun h ↦ h.1 tri)).2

/-- Any ordering of a triangle determines the numbering of the end. -/
private theorem number (c : EndColours M b f) (tri : TriangleAt M b)
    (ik : f I ≠ f K) (kp : f K ≠ f P) (pi : f P ≠ f I) :
    ∃ h : Vertex M → Fin 3, EndColours M b h ∧ h I = 0 ∧ h K = 2 ∧ h P = 1 := by
  let h (U : Vertex M) : Fin 3 := if f U = f I then 0 else if f U = f K then 2 else 1
  have same (U V : Vertex M) : h U = h V ↔ f U = f V := by
    unfold h
    split_ifs <;> omega
  obtain ⟨⟨U,V,u,v,ne⟩,proper,adj,_⟩ := c
  refine ⟨h,⟨⟨U,V,u,v,mt (same U V).mp ne⟩,
    fun A B a l e ↦ mt (same A B).mp (proper A B a l e),
    fun A B a l x e ↦ adj A B a l x (mt (same A B).mpr e),
    fun n ↦ (n tri).elim⟩,?_,?_,?_⟩ <;> simp [h,ik.symm,kp.symm,pi]

/-- At either end, arrows to the other end advance by one. -/
def Advances (G : Diagram M) (b : ℕ) (f g : Vertex M → Fin 3) :=
  ∀ I J : Vertex M, I.EndAt b → J.EndAt (7 - b) → Arc G True I J → g J = f I + 1

include free links in
private theorem advanceOfThree (blue : Blue b)
    (c : EndColours M b f) (d : EndColours M (7 - b) g)
    (i : I.EndAt b) (k : K.EndAt b) (p : P.EndAt b)
    (j : J.EndAt (7 - b)) (l : L.EndAt (7 - b)) (q : Q.EndAt (7 - b))
    (ij : Arc G True I J) (kl : Arc G True K L) (pq : Arc G True P Q)
    (x : f I = 0) (y : f K = 2) (z : f P = 1)
    (a : g J = 1) (h : g L = 0) (t : g Q = 2) : Advances G b f g := by
  intro U V u v uv
  have tr {A B : Vertex M} (r : A.EndAt b) (s : B.EndAt (7 - b))
      (e : Arc G True A B) (eq : f U = f A) :=
    (d.targetIff free links c blue v u s r (uv.flip (uv.edge.symm free))
      (e.flip (e.edge.symm free))).mpr eq
  rcases show f U = f I ∨ f U = f K ∨ f U = f P by omega with m|m|m
  · rw [tr i j ij m,m,x,a]; decide
  · rw [tr k l kl m,m,y,h]; decide
  rw [tr p q pq m,m,z,t]; decide

include free links in
theorem mixedNumbering (G : Diagram M) (blue : Blue b) (tri : TriangleAt M b) :
    ∃ f g, EndColours M b f ∧ EndColours M (7 - b) g ∧
      Advances G b f g ∧ Advances G (7 - b) g f := by
  obtain ⟨I,_,_,i,_⟩ := id tri
  obtain ⟨K,t⟩ := mixedPath₂At free links G True blue i
  obtain ⟨P,u⟩ := mixedPath₂At free links G True blue t.stop
  obtain ⟨R,v⟩ := mixedPath₂At free links G True blue u.stop
  obtain ⟨J,j,ij,jk⟩ := t.via
  obtain ⟨L,l,kl,lp⟩ := u.via
  obtain ⟨Q,q,pq,qr⟩ := v.via
  have liftEnd {W : Vertex M} (h : W.EndAt b) : W.EndAt (7 - (7 - b)) := by rwa [bd blue]
  obtain ⟨f,c⟩ := endColours free links blue j
  obtain ⟨g,d⟩ := endColours free links (br blue) (liftEnd i)
  obtain ⟨ik,kp,pi,_⟩ := t.six free links u v blue c d tri
  obtain ⟨f',c',x,y,z⟩ := number c tri ik kp pi
  obtain ⟨_,_,_,ri⟩ := t.six free links u v blue c' d tri
  have jl := mt (d.targetIff free links c blue j i l t.stop
    (ij.flip (ij.edge.symm free)) (kl.flip (kl.edge.symm free))).mp ik
  have lq := mt (d.targetIff free links c blue l t.stop q u.stop
    (kl.flip (kl.edge.symm free)) (pq.flip (pq.edge.symm free))).mp kp
  have qj := mt (d.targetIff free links c blue q u.stop j i
    (pq.flip (pq.edge.symm free)) (ij.flip (ij.edge.symm free))).mp pi
  obtain ⟨g',d',h,a,r⟩ := number d ((sameTriangleStatus free links blue).mp tri) lq qj jl
  have c'' : EndColours M (7 - (7 - b)) f' := by rwa [bd blue]
  exact ⟨f',g',c',d',advanceOfThree free links blue c' d' i t.stop u.stop j l q
    ij kl pq x y z r h a,advanceOfThree free links (br blue) d' c'' l q j
    (liftEnd u.stop) (liftEnd v.stop) (liftEnd t.stop) lp qr jk h a r z (ri.trans x) y⟩

include free links in
/-- The same numbering works for edges within either end. At each
endpoint compare with the chord of a two-step walk. -/
theorem Advances.within (out : Advances G b f g) (back : Advances G (7 - b) g f)
    (blue : Blue b) (c : EndColours M b f) (i : I.EndAt b) (k : K.EndAt b)
    (ik : Arc G True I K) : f K = f I + 1 := by
  have liftEnd {W : Vertex M} (h : W.EndAt b) : W.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have rot : ∀ x : Fin 3, x + 1 + 1 + 1 = x := by decide
  obtain ⟨_,H,h,hi⟩ := links.arcs free G True (br blue) (liftEnd i)
  obtain ⟨_,J,j,jh⟩ := links.arcs free G True blue h
  have ji := jh.chord free hi blue j h i
  have ij := jh.prev free (ji.symm free) (hi.edge.symm free)
  by_cases a : K.Active (7 - b) ∨ J.Active (7 - b)
  · rw [c.eqOfMiss free k j a (ik.fork ij),back _ _ h (liftEnd i) hi,out _ _ j h jh,rot]
  obtain ⟨R,t⟩ := mixedPath₂At free links G True blue k
  obtain ⟨L,l,kl,lr⟩ := t.via
  have kr := kl.chord free lr blue k l t.stop
  have rk := kl.prev free (kr.symm free) (lr.edge.symm free)
  have ar := chordActive free blue k l t.stop kl lr (not_or.mp a).1
  rw [c.eqOfMiss free i t.stop (.inr ar) (ik.join free rk),back _ _ l (liftEnd t.stop) lr,
    out _ _ k l kl,rot]

def AtEither (I : Vertex M) := I.EndAt 4 ∨ I.EndAt 3

/-- A common cyclic numbering, including limits shared by both ends. -/
structure EndNumbering (G : Diagram M) (k : Vertex M → Fin 3) : Prop where
  colours : ∀ b, Blue b → EndColours M b k
  advance : ∀ I J : Vertex M, I.AtEither → J.AtEither → Arc G True I J → k J = k I + 1

private theorem changeMap {k : Vertex M → Fin 3} (c : EndColours M b f)
    (e : ∀ I : Vertex M, I.EndAt b → k I = f I) : EndColours M b k := by
  obtain ⟨⟨A,B,a,l,ne⟩,p,t,n⟩ := c
  refine ⟨⟨A,B,a,l,by rwa [e A a,e B l]⟩,fun U V u v r ↦ ?_,
    fun U V u v x m ↦ ?_,fun h U u ↦ ?_⟩
  · rw [e U u,e V v]
    exact p _ _ u v r
  · rw [e U u,e V v] at m
    exact t _ _ u v x m
  rw [e U u]
  exact n h U u

include free links in
/-- Once both signs occur at every limit, a triangle at one end
forces a common numbering on the entire union, even for infinite ends. -/
theorem endNumberingOfTriangle (G : Diagram M) (tri : TriangleAt M 4) :
    ∃ k, EndNumbering G k := by
  classical
  have lo : Blue 4 := .inr rfl
  have hi : Blue 3 := .inl rfl
  obtain ⟨f,g,c,d,out,back⟩ := mixedNumbering free links G lo tri
  have low {U V : Vertex M} := out.within free links (I := U) (K := V) back lo c
  have high {U V : Vertex M} := back.within free links (I := U) (K := V) out hi d
  let k (A : Vertex M) := if A.EndAt 4 then f A else g A
  have a (A : Vertex M) (l : A.EndAt 4) : k A = f A := by simp [k,l]
  have h (A : Vertex M) (u : A.EndAt 3) : k A = g A := by
    by_cases l : A.EndAt 4
    · obtain ⟨_,B,r,ba⟩ := links.arcs free G True lo u
      exact (a A l).trans ((low r l ba).trans (out _ _ r u ba).symm)
    simp [k,l]
  refine ⟨k,fun b blue ↦ ?_,?_⟩
  · rcases blue with rfl|rfl
    · exact changeMap d h
    exact changeMap c a
  rintro A B (u|u) (v|v) t
  · rw [a A u,a B v]; exact low u v t
  · rw [a A u,h B v]; exact out _ _ u v t
  · rw [h A u,a B v]; exact back _ _ u v t
  rw [h A u,h B v]; exact high u v t

include free in
theorem endNumbering [Nonempty X] (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})
    (G : Diagram M) : ∃ k, EndNumbering G k :=
  endNumberingOfTriangle free (linkedOfFinite free finite) G
    (triangleAtEachEnd free finite (.inr rfl))

end RACatalog.S0N2.RA79.PageCover.Vertex
