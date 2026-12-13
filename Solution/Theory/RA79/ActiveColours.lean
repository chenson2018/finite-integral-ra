/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActiveTargets

/-! # Two or three colours on each end with both mixed signs, with exact adjacency at centres -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J K P Q R U V : Vertex M} {b : ℕ}
  {G : Diagram M} {s : Prop}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (links : LinkedEnds M)

theorem Arc.flip (ip : Arc G s I P) (rev : P.Adj I) : Arc G (¬ s) P I :=
  ⟨rev,ip.reverse⟩

include free links in
theorem activePair (G : Diagram M) (blue : Blue b) (i : I.EndAt (7 - b)) :
    ∃ P Q, P.EndAt b ∧ Q.EndAt b ∧ Arc G True I P ∧ Arc G False I Q ∧
      (P.Active (7 - b) ∨ Q.Active (7 - b)) := by
  obtain ⟨⟨P,p,ip⟩,Q,q,qi⟩ := links.arcs free G True blue i
  have qp := qi.chord free ip blue q i p
  have iq : Arc G False I Q := ⟨qi.edge.symm free,qi.reverse.trans (by simp)⟩
  have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have q' : Q.EndAt (7 - (7 - b)) := by rwa [bd blue]
  refine ⟨P,Q,p,q,ip,iq,?_⟩
  rcases centreOnTriangle free (br blue) q' p' i qi.edge (ip.edge.symm free) qp with h|h
  · obtain ⟨_,m⟩ := h.mid (br blue)
    exact .inr ⟨_,_,i,m⟩
  obtain ⟨_,m⟩ := h.mid (br blue)
  exact .inl ⟨_,_,i,m⟩

include free in
theorem targetEdge (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt (7 - b))
    (p : P.EndAt b) (q : Q.EndAt b) (ij : I.Adj J)
    (ip : Arc G s I P) (jq : Arc G s J Q)
    (active : P.Active (7 - b) ∨ Q.Active (7 - b)) : P.Adj Q := by
  by_contra n
  have z := inactiveTargets free blue j i q p ij jq ip (fun t ↦ n (t.symm free))
  exact active.elim z.2 z.1

include free in
private theorem transferTriangle (blue : Blue b)
    (i : I.EndAt (7 - b)) (j : J.EndAt (7 - b)) (k : K.EndAt (7 - b))
    (p : P.EndAt b) (q : Q.EndAt b) (r : R.EndAt b) (ij : I.Adj J) (jk : J.Adj K)
    (ki : K.Adj I) (ip : Arc G s I P) (jq : Arc G s J Q) (kr : Arc G s K R)
    (ap : P.Active (7 - b)) (aq : Q.Active (7 - b)) :
    P.Adj Q ∧ Q.Adj R ∧ R.Adj P :=
  ⟨targetEdge free blue i j p q ij ip jq (.inl ap),
    targetEdge free blue j k q r jk jq kr (.inl aq),
    targetEdge free blue k i r p ki kr ip (.inr ap)⟩

def ActiveTriangle (M : code.Rep X) (b : ℕ) :=
  ∃ P Q R : Vertex M, P.EndAt b ∧ Q.EndAt b ∧ R.EndAt b ∧ P.Active (7 - b) ∧
    Q.Active (7 - b) ∧ P.Adj Q ∧ Q.Adj R ∧ R.Adj P

include free links in
/-- Choose two targets of the same direction which are both centres.
The third target need not be a centre. -/
theorem TriangleAt.transfer (blue : Blue b) (tri : TriangleAt M (7 - b)) :
    ActiveTriangle M b := by
  obtain ⟨I,J,K,i,j,k,ij,jk,ki⟩ := tri
  obtain ⟨G⟩ := diagram free I
  obtain ⟨P,A,p,a,ip,ia,t⟩ := activePair free links G blue i
  obtain ⟨Q,B,q,l,jq,jb,u⟩ := activePair free links G blue j
  obtain ⟨R,C,r,c,kr,kc,v⟩ := activePair free links G blue k
  rcases t with x|x <;> rcases u with y|y
  · exact ⟨P,Q,R,p,q,r,x,y,transferTriangle free blue i j k p q r ij jk ki ip jq kr x y⟩
  · rcases v with z|z
    · exact ⟨R,P,Q,r,p,q,z,x,transferTriangle free blue k i j r p q ki ij jk kr ip jq z x⟩
    exact ⟨B,C,A,l,c,a,y,z,transferTriangle free blue j k i l c a jk ki ij jb kc ia y z⟩
  · rcases v with z|z
    · exact ⟨Q,R,P,q,r,p,y,z,transferTriangle free blue j k i q r p jk ki ij jq kr ip y z⟩
    exact ⟨C,A,B,c,a,l,z,x,transferTriangle free blue k i j c a l ki ij jk kc ia jb z x⟩
  exact ⟨A,B,C,a,l,c,x,y,transferTriangle free blue i j k a l c ij jk ki ia jb kc x y⟩

theorem ActiveTriangle.triangle (t : ActiveTriangle M b) : TriangleAt M b := by
  obtain ⟨P,Q,R,p,q,r,_,_,h⟩ := t
  exact ⟨P,Q,R,p,q,r,h⟩

include free links in
theorem sameTriangleStatus (blue : Blue b) : TriangleAt M b ↔ TriangleAt M (7 - b) := by
  constructor
  · intro t
    exact (TriangleAt.transfer free links (br blue) (by rwa [bd blue])).triangle
  exact fun t ↦ (t.transfer free links blue).triangle

include free links in
/-- Even at a vertex which is never a centre, the active non-neighbours
at the same end form an independent set. -/
theorem activeOutside (blue : Blue b) (i : I.EndAt (7 - b)) (u : U.EndAt (7 - b))
    (v : V.EndAt (7 - b)) (au : U.Active b) (av : V.Active b)
    (ui : ¬ U.Adj I) (vi : ¬ V.Adj I) : ¬ U.Adj V := by
  intro uv
  have n : ¬ I.Active b := fun h ↦ h.outside free links blue i u v ui vi uv
  obtain ⟨G⟩ := diagram free I
  have step {H : Vertex M} {d : Prop} (h : H.EndAt b) (uh : Arc G d U H)
      (a : H.Active (7 - b)) : False := by
    obtain ⟨⟨P,p,ip⟩,_⟩ := links.arcs free G d blue i
    obtain ⟨⟨L,l,vl⟩,_⟩ := links.arcs free G d blue v
    have ap : P.Active (7 - b) := by
      rcases oneMid free blue i p ip.edge with ⟨_,m⟩|⟨_,m⟩
      · exact (n ⟨_,_,p,m⟩).elim
      exact ⟨_,_,i,m⟩
    have p' : P.EndAt (7 - (7 - b)) := by rwa [bd blue]
    have h' : H.EndAt (7 - (7 - b)) := by rwa [bd blue]
    have l' : L.EndAt (7 - (7 - b)) := by rwa [bd blue]
    have nh : ¬ H.Adj P := fun hp ↦ ui (targetEdge free (br blue) h' p' u i hp
      (uh.flip (uh.edge.symm free)) (ip.flip (ip.edge.symm free)) (by rw [bd blue]; exact .inl au))
    have nl : ¬ L.Adj P := fun lp ↦ vi (targetEdge free (br blue) l' p' v i lp
      (vl.flip (vl.edge.symm free)) (ip.flip (ip.edge.symm free)) (by rw [bd blue]; exact .inl av))
    exact ap.outside free links (br blue) p' h' l' nh nl
      (targetEdge free blue u v h l uv uh vl (.inl a))
  obtain ⟨H,L,h,l,uh,ul,t⟩ := activePair free links G blue u
  exact t.elim (step h uh) (step l ul)

include free links in
private theorem sameTest (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt (7 - b))
    (p : P.EndAt (7 - b)) (ai : I.Active b) (ap : P.Active b) (ij : ¬ I.Adj J) :
    I.Adj P ↔ J.Adj P := by
  constructor
  · intro ip
    by_contra h
    exact activeOutside free links blue j i p ai ap ij (fun e ↦ h (e.symm free)) ip
  intro jp
  by_contra h
  exact ai.outside free links blue i j p (fun e ↦ ij (e.symm free))
    (fun e ↦ h (e.symm free)) jp

/-- Across colours the only possible missing edges have two inactive endpoints. -/
def EndColours (M : code.Rep X) (b : ℕ) (k : Vertex M → Fin 3) : Prop :=
  (∃ P J, P.EndAt b ∧ J.EndAt b ∧ k P ≠ k J) ∧
  (∀ U V, U.EndAt b → V.EndAt b → U.Adj V → k U ≠ k V) ∧
  (∀ U V, U.EndAt b → V.EndAt b → U.Active (7 - b) → k U ≠ k V → U.Adj V) ∧
  (¬ TriangleAt M b → ∀ U, U.EndAt b → k U ≠ 2)

include free links in
theorem endColours (blue : Blue b) (i : I.EndAt (7 - b)) :
    ∃ k, EndColours M b k := by
  classical
  have liftEnd {W : Vertex M} (w : W.EndAt b) : W.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have outside {A B C : Vertex M} (a : A.EndAt b) (l : B.EndAt b) (d : C.EndAt b)
      (ac : A.Active (7 - b)) (n : ¬ B.Adj A) (m : ¬ C.Adj A) : ¬ B.Adj C :=
    ac.outside free links (br blue) (liftEnd a) (liftEnd l) (liftEnd d) n m
  have eq {A B C : Vertex M} (a : A.EndAt b) (l : B.EndAt b) (d : C.EndAt b)
      (ac : A.Active (7 - b)) (cc : C.Active (7 - b)) (n : ¬ A.Adj B) :
      A.Adj C ↔ B.Adj C :=
    sameTest free links (br blue) (liftEnd a) (liftEnd l) (liftEnd d) ac cc n
  by_cases tri : TriangleAt M b
  · obtain ⟨P,J,_,p,j,_,ap,aj,pj,_⟩ :=
      TriangleAt.transfer free links blue ((sameTriangleStatus free links blue).mp tri)
    let k (A : Vertex M) : Fin 3 := if ¬ A.Adj P then 0 else if ¬ A.Adj J then 1 else 2
    refine ⟨k,⟨P,J,p,j,by simp [k,irreflexive free P,irreflexive free J,pj.symm free]⟩,
      fun U V u v e same ↦ ?_,fun U V u v au ne ↦ ?_,fun n ↦ (n tri).elim⟩
    · by_cases s : U.Adj P <;> by_cases t : U.Adj J <;> by_cases w : V.Adj P <;>
        by_cases z : V.Adj J <;> simp only [k,s,t,w,z,not_true_eq_false,not_false_eq_true,
          ite_true,ite_false] at same <;> try contradiction
      all_goals
        try first | exact outside p u v ap s w e | exact outside j u v aj t z e
      obtain ⟨F⟩ := diagram free P
      have a := F.cycSign pj (Adj.symm free s) (Adj.symm free t)
      have c := F.cycSign pj (Adj.symm free w) (Adj.symm free z)
      have d := F.cycSign (Adj.symm free s) (Adj.symm free w) e
      clear * - a c d
      tauto
    by_contra n
    exact ne (by simp only [k,eq u v p au ap n,eq u v j au aj n])
  obtain ⟨G⟩ := diagram free I
  obtain ⟨P,J,p,j,ip,ij,h⟩ := activePair free links G blue i
  have jp := (ij.flip (ij.edge.symm free)).chord free
    (show Arc G (¬ False) I P from ⟨ip.edge,ip.sign.trans (by simp)⟩) blue j i p
  have pair : ∃ A B : Vertex M, A.EndAt b ∧ B.EndAt b ∧ A.Active (7 - b) ∧ B.Adj A := by
    rcases h with a|a
    · exact ⟨P,J,p,j,a,jp⟩
    exact ⟨J,P,j,p,a,jp.symm free⟩
  obtain ⟨A,B,a,l,aa,ba⟩ := pair
  let k (U : Vertex M) : Fin 3 := if U.Adj A then 1 else 0
  refine ⟨k,⟨A,B,a,l,by simp [k,irreflexive free A,ba]⟩,
    fun U V u v e same ↦ ?_,fun U V u v au ne ↦ ?_,fun _ U _ ↦ ?_⟩
  · by_cases s : U.Adj A <;> by_cases t : V.Adj A <;> simp [k,s,t] at same
    · exact tri ⟨U,V,A,u,v,a,e,t,s.symm free⟩
    exact outside a u v aa s t e
  · by_contra n
    exact ne (by simp only [k,eq u v a au aa n])
  unfold k
  split <;> decide

end RACatalog.S0N2.RA79.PageCover.Vertex
