/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MixedDiamond

/-! # Four limits at each end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D H K P : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

def FourAt (M : code.Rep X) (b : ℕ) :=
  ∃ P Q R S : Vertex M, P.EndAt b ∧ Q.EndAt b ∧ R.EndAt b ∧ S.EndAt b ∧
    P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ Q ≠ R ∧ Q ≠ S ∧ R ≠ S

private theorem uniqueThird (few : ¬ FourAt M b) (a : A.EndAt b) (l : B.EndAt b)
    (al : A ≠ B) (h : H.EndAt b) (ha : H ≠ A) (hl : H ≠ B)
    (k : K.EndAt b) (ka : K ≠ A) (kl : K ≠ B) : H = K := by
  by_contra n
  exact few ⟨A,B,H,K,a,l,h,k,al,Ne.symm ha,Ne.symm ka,Ne.symm hl,Ne.symm kl,n⟩

include free in
/-- An internal contact in P at a realization of C requires another
neighbour of C at a finite end. Take a private witness at that end
for the realization against its contact in P. -/
theorem Inside.extraAtFinite {d : ℕ} (i : C.Inside P d) (r : Red d) (blue : Blue b)
    (sm : Set.Finite {I : Vertex M | I.EndAt b}) :
    ∃ Q : Vertex M, Q.EndAt b ∧ C.Adj Q ∧ Q ≠ P := by
  obtain ⟨F,f⟩ := observe free sm C
  obtain ⟨x,o,⟨_,y,py,e⟩,t⟩ := i F
  obtain ⟨Q,q,qx,qy⟩ := privateEnd (M := M) (x := x) (y := y) (e.symm ▸ r) blue
  let W : Vertex M := ⟨Q,q.limit⟩
  refine ⟨W,q,(f x o t W q).mp qx,fun h ↦ qy ?_⟩
  change W.val y
  rwa [h]

variable (sm : Set.Finite {I : Vertex M | I.EndAt b}) (few : ¬ FourAt M b)

include free sm few in
/-- Avoid a third vertex at the short end. Both signs occur among the
remaining two, forcing adjacency. -/
private theorem shortEdge (blue : Blue b) (l : B.EndAt b) (h : H.EndAt b) (p : P.EndAt b)
    (bh : B ≠ H) (bp : B ≠ P) (hp : H ≠ P) : B.Adj H := by
  obtain ⟨A,a,ap⟩ := avoidAt free (br blue) P
  obtain ⟨G⟩ := diagram free A
  obtain ⟨U,u,au,t⟩ := G.signsAtFiniteEnd free blue sm a (.inl rfl)
  obtain ⟨V,v,av,s⟩ := G.signsAtFiniteEnd free blue sm a (.inr rfl)
  have uv : U.Adj V := by
    apply (G.fullLink free blue a u v au av).mpr
    unfold Diagram.arrow
    omega
  have up : U ≠ P := fun e ↦ ap (e ▸ au)
  have vp : V ≠ P := fun e ↦ ap (e ▸ av)
  have choice {W : Vertex M} (w : W.EndAt b) (wp : W ≠ P) : W = B ∨ W = H := by
    by_contra! n
    exact few ⟨B,H,P,W,l,h,p,w,bh,bp,n.1.symm,hp,n.2.symm,wp.symm⟩
  rcases choice u up with rfl|rfl <;> rcases choice v vp with e|e <;> rw [e] at uv
  · exact (irreflexive free _ uv).elim
  · exact uv
  · exact uv.symm free
  exact (irreflexive free _ uv).elim

include free sm few in
private theorem noShortCentre (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b)
    (m : Mid A B C b) : False := by
  obtain ⟨D,d,ad,bd'⟩ := m.openTriangle free blue a
  obtain ⟨P,p,cp,ap⟩ := privateAtFinite free blue sm (m.right.symm free)
  have cb := (m.disjoint free m).1
  have cd : ¬ C.Adj D := fun z ↦ m.misses free (ad.symm free) (bd'.symm free) (z.symm free)
  have bd : B ≠ D := fun e ↦ irreflexive free _ (e ▸ bd' : D.Adj D)
  have pb : P ≠ B := fun e ↦ cb (e ▸ cp)
  have pd : P ≠ D := fun e ↦ cd (e ▸ cp)
  have only {W : Vertex M} (w : W.EndAt b) (cw : C.Adj W) : W = P :=
    uniqueThird few l d bd w (fun e ↦ cb (e ▸ cw)) (fun e ↦ cd (e ▸ cw)) p pb pd
  have single {W : Vertex M} (w : W.EndAt b) (n : ¬ W.Adj P) : W = P := by
    by_cases wb : W = B
    · exact (n (wb.symm ▸ shortEdge free sm few blue l p d pb.symm bd pd)).elim
    by_cases wd : W = D
    · exact (n (wd.symm ▸ shortEdge free sm few blue d p l pd.symm bd.symm pb)).elim
    exact uniqueThird few l d bd w wb wd p pb pd
  have part (W : Vertex M) (w : W.EndAt b) : W.Adj C ↔ ¬ W.Adj P := by
    constructor
    · intro wc
      rw [only w (wc.symm free)]
      exact irreflexive free P
    intro n
    rw [single w n]
    exact cp.symm free
  obtain ⟨W,w,wc,i⟩ := insideClass free blue sm
    (fun Q _ q _ n v ↦ (single q v) ▸ n) part (.inl rfl)
  obtain ⟨V,v,cv,ne⟩ := i.extraAtFinite free (.inl rfl) blue sm
  exact ne ((only v cv).trans (only w (wc.symm free)).symm)

include free in
/-- Two opposite interpolations along the same edge force a blue cycle. -/
theorem noReverseBridge {T : Vertex M} (blue : Blue b) (bk : B.Adj K)
    (ba : B.Adj A) (bc : B.Adj C) (kc : K.Adj C) (s : Interpolates B A C b)
    (kd : K.Adj D) (kt : K.Adj T) (bt : B.Adj T) (u : Interpolates K D T b) : False := by
  classical
  have ct : ¬ C.Adj T := by
    intro ct
    obtain ⟨G⟩ := diagram free B
    have i := G.cycSign bk bc kc
    have j := G.cycSign bk bt kt
    have l := G.cycSign bc bt ct
    clear * - i j l
    tauto
  obtain ⟨x,f⟩ := thinOn free B {A,C,K,T}
  obtain ⟨y,g⟩ := thinOn free K {B,C,D,T}
  obtain ⟨E,e⟩ := C.property.contactTest free T.property
  obtain ⟨z,o,⟨xz,zy⟩,p⟩ := s x y (f A (by simp) ba) (f C (by simp) bc)
    (g B (by simp) (bk.symm free)) (g C (by simp) kc) E
  obtain ⟨w,_,⟨yw,wx⟩,q⟩ := u y x (g D (by simp) kd) (g T (by simp) kt)
    (f K (by simp) bk) (f T (by simp) bt) {z}
  exact tri blue xz (step M blue zy yw (mt (q z (by simp)).mpr (mt (e z o p).mp ct))) wx

include free in
/-- Each end contains four distinct limits even if the other end is infinite. -/
theorem fourAtEachEnd [Nonempty X] (blue : Blue b) : FourAt M b := by
  classical
  by_cases small : Set.Finite {I : Vertex M | I.EndAt b}
  · by_contra fail
    obtain ⟨e,t,U,V,L,H,u,v,l,h,uv,ul,vl,uh,vh⟩ := mixedDiamond free
    have triangle : ∃ A D B : Vertex M, A.EndAt (7 - b) ∧ D.EndAt (7 - b) ∧
        B.EndAt b ∧ A.Adj B ∧ D.Adj B ∧ A.Adj D := by
      by_cases eq : e = b
      · subst e
        exact ⟨U,L,V,u,l,v,uv,vl.symm free,ul⟩
      have eq' : e = 7 - b := by unfold Blue at blue t; omega
      subst e
      rw [bd blue] at u
      exact ⟨V,H,U,v,h,u,uv.symm free,uh.symm free,vh⟩
    obtain ⟨A,D,B,a,d,s,ab,db,ad⟩ := triangle
    rcases centreOnTriangle free blue a d s ab db ad with c|c
    · obtain ⟨_,m⟩ := c.mid blue
      exact noShortCentre free small fail blue a s m
    obtain ⟨_,m⟩ := c.mid blue
    exact noShortCentre free small fail blue d s m
  have inf : Set.Infinite {I : Vertex M | I.EndAt b} := small
  obtain ⟨A,a⟩ := inf.nonempty
  obtain ⟨B,l,u⟩ := inf.exists_notMem_finset {A}
  obtain ⟨C,c,v⟩ := inf.exists_notMem_finset {A,B}
  obtain ⟨D,d,w⟩ := inf.exists_notMem_finset {A,B,C}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at u v w
  exact ⟨A,B,C,D,a,l,c,d,Ne.symm u,Ne.symm v.1,Ne.symm w.1,Ne.symm v.2,
    Ne.symm w.2.1,Ne.symm w.2.2⟩

include free in
theorem fourAtSomeEnd [Nonempty X] : ∃ b, Blue b ∧ FourAt M b :=
  ⟨3,.inl rfl,fourAtEachEnd free (.inl rfl)⟩

end RACatalog.S0N2.RA79.PageCover.Vertex

namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra PageCover Vertex Deletion

/-- In the absence of a half-graph, at least four distinct red
neighbourhood limits occur together at the low end or the high end. -/
theorem catalogHalfOrFourAtEnd {X : Type*} {N : AtomicNetwork ra79 X}
    (sat : N.Saturated) (root : X) :
    let M := sound.repOfNetwork sat
    (∃ x y c e, HalfGraph M x y c e) ∨ ∃ b, Blue b ∧ FourAt M b := by
  classical
  let : Nonempty X := ⟨root⟩
  let M := sound.repOfNetwork sat
  by_cases free : ∃ x y c e, HalfGraph M x y c e
  · exact .inl free
  push Not at free
  exact .inr (fourAtSomeEnd free)

end RACatalog.S0N2.RA79
