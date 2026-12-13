/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.WallExtremes

/-!
# A half-graph when every rich set has thin pairs in 79₈₃

Put almost the entire wall of P below the cut of Q and above the cut
of S. A high point on the old wall sees upper points of Q in red.
This bounds the common upper class. The two new walls cannot meet,
since a shared point would force infinitely many points in the upper
class of S on the wall of Q, where a finite contact test allows one.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X}

theorem ThinRich.noNested (few : ThinRich M) : ¬ Nested M := by
  rintro ⟨A,T,r,s,i,u⟩
  exact i (((few _ r).oneMeet u).finite.subset (fun x h ↦ ⟨s x h,h⟩))

namespace Frame

variable (P Q S : Frame M) (few : ThinRich M)

include few in
theorem aboveWallOfThin [Nonempty X] :
    ∃ S : Frame M, P.Far S ∧ ∃ E : Finset X, ∀ x, P.W x → x ∉ E → S.forward.H x := by
  obtain ⟨T,t⟩ := (BlueDual.reflect P).belowWallOfThin few.dual
  obtain ⟨E,_,e⟩ := t.exceptions
  have aux : ∃ S : Frame (BlueDual.dual (BlueDual.dual M)),
      Set.Finite {x | P.W x ∧ S.W x} ∧ ∀ x, P.W x → x ∉ E → S.forward.H x := by
    refine ⟨BlueDual.reflect T,t.ww.finite,fun x w n ↦ ?_⟩
    change BlueDual.swap (T.f x) = 4
    rw [show T.f x = 3 from e x w n]
    rfl
  rw [BlueDual.twice] at aux
  obtain ⟨S,f,a⟩ := aux
  exact ⟨S,f,E,a⟩

include few in
theorem sharedForcesHigh (small : Set.Finite {x | P.forward.H x ∧ Q.forward.H x})
    {x} (p : P.W x) (q : Q.W x) :
    Set.Infinite {y | P.forward.H y ∧ Q.W y} := by
  have fin : Set.Finite {x | (BlueDual.reflect P).forward.L x ∧
      (BlueDual.reflect Q).forward.L x} :=
    small.subset fun y h ↦ ⟨(BlueDual.low P y).mp h.1,(BlueDual.low Q y).mp h.2⟩
  apply ((BlueDual.reflect P).sharedForcesLow (BlueDual.reflect Q) fin
    ((BlueDual.reflect Q).lowAvailableOfThin few.dual) (x := x) p q).mono
  intro y h
  exact ⟨(BlueDual.low P y).mp h.1,h.2⟩

include few in
theorem upperMeet [Nonempty X] (below : P.BelowWall Q)
    {E : Finset X} (above : ∀ x, P.W x → x ∉ E → S.forward.H x) :
    Set.Subsingleton {x | S.forward.H x ∧ Q.forward.H x} := by
  classical
  obtain ⟨D,_,d⟩ := below.exceptions
  obtain ⟨_,_,get⟩ := P.highLeavesOfThin few
  apply (few _ (S.colourRich (.inr rfl))).oneMeet
  intro F
  obtain ⟨h,w,_,hi⟩ := get (D ∪ E ∪ F)
  have out : h ∉ D ∪ E ∪ F := by
    intro m
    have := hi h m
    rw [M.L_self] at this
    unfold Red at this
    omega
  have l := d h w fun m ↦ out (by simp [m])
  exact ⟨h,fun m ↦ out (by simp [m]),above h w (fun m ↦ out (by simp [m])),
    fun x m u ↦ (hi x (by simp [m])).resolve_right (Q.forward.cut x h u l)⟩

variable (none : ∀ x y a b, ¬ HalfGraph M x y a b)

include few none in
theorem oneContact {A : X → Prop} (rich : Rich M A) (often : P.Often A) :
    Set.Subsingleton {x | A x ∧ P.W x} := by
  classical
  obtain ⟨E,t⟩ := P.commonContactTest none often
  have r : RichIn M A P.W := by
    intro F
    obtain ⟨x,n,h⟩ := rich (E ∪ F)
    exact ⟨x,fun m ↦ n (Finset.mem_union_right _ m),
      t x (fun y m _ ↦ h y (Finset.mem_union_left _ m)),
      fun y m ↦ h y (Finset.mem_union_right _ m)⟩
  have s := (few _ P.richW).oneMeet r
  exact fun _ a _ b ↦ s a.symm b.symm

include none few in
theorem conflict [Nonempty X] (b : P.b = 3) : False := by
  classical
  obtain ⟨Q,r⟩ := P.belowWallOfThin few
  obtain ⟨p,g⟩ := P.highLeavesOfThin few
  have eq := (r.orientation none g).trans b.symm
  obtain ⟨S,f,E,e⟩ := P.aboveWallOfThin few
  have far : P.Far Q := r.ww.finite
  have o := (Q.finiteWallIff P none few.noNested eq).mp far.symm
  have often : Q.Often S.forward.H := by
    intro F
    obtain ⟨x,l,w,t⟩ := o (E ∪ F)
    have out : x ∉ E := by
      intro m
      have := (t x (Finset.mem_union_left _ m)).trans (Q.fl _ l)
      rw [M.L_self] at this
      have := Q.blue
      omega
    exact ⟨x,l,e x w out,fun y m ↦ t y (Finset.mem_union_right _ m)⟩
  have atMost := Q.oneContact few none (S.colourRich (.inr rfl)) often
  obtain ⟨x,q,s⟩ := (((P.threeWalls Q S none).resolve_left fun h ↦ h far).resolve_left
    fun h ↦ h f).nonempty
  exact S.sharedForcesHigh Q few (P.upperMeet Q S few r e).finite s q atMost.finite

end Frame

theorem ThinRich.half [Nonempty X] (few : ThinRich M) : ∃ x y a b, HalfGraph M x y a b := by
  by_contra! none
  obtain ⟨P,_⟩ := avoidSign M (Classical.arbitrary X) (.inl rfl)
  obtain ⟨Q,r⟩ := P.belowWallOfThin few
  obtain ⟨_,h⟩ := P.highLeavesOfThin few
  exact Q.conflict few none (r.orientation none h)

theorem catalogPairOrHalf {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    PairedLayers R ∨ ∃ x y a b, HalfGraph R x y a b := by
  have : Nonempty X := ⟨root⟩
  exact (thinOrPair _).elim (fun few ↦ .inr few.half) .inl

/-- In the absence of a half-graph there is a red complete tripartite
subgraph with a two-element part and two fixed infinite parts.
The directions are made explicit below. -/
theorem pairParts [Nonempty X] (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ I : Finset X, I.card = 2 ∧ Tripartite M I := by
  obtain ⟨I,c,l⟩ := (thinOrPair M).resolve_left (fun few ↦ by
    obtain ⟨x,y,a,b,h⟩ := few.half
    exact none x y a b h)
  refine ⟨I,c,l.simultaneous (Finset.card_pos.mp (by omega)) ?_⟩
  intro persist
  obtain ⟨_,x,y,a,b,h,_⟩ := persist.anchored
  exact none x y a b h

theorem catalogPairParts {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    (∃ I : Finset X, I.card = 2 ∧ Tripartite R I) ∨ ∃ x y a b, HalfGraph R x y a b := by
  have : Nonempty X := ⟨root⟩
  apply or_iff_not_imp_right.mpr
  push Not
  exact fun none ↦ pairParts none

/-- A blue pair and two infinite blue chains, with all the red arrows
between parts following the same cycle. -/
def PairChains (M : code.Rep X) :=
  ∃ (p q : X) (x y : ℕ → X), M.L p q = 3 ∧ BlueChain M x ∧ BlueChain M y ∧
    ∀ i j, M.L p (x i) = 1 ∧ M.L q (x i) = 1 ∧ M.L (x i) (y j) = 1 ∧
      M.L (y j) p = 1 ∧ M.L (y j) q = 1

theorem Tripartite.pairChains {I : Finset X} (h : Tripartite M I) (c : I.card = 2) :
    PairChains M := by
  classical
  obtain ⟨T,U,t,u,f,g,r⟩ := h
  obtain ⟨x,bx,s⟩ := chainIn M t
  obtain ⟨y,by',w⟩ := chainIn M u
  have go {a b : ℕ → X} (ba : BlueChain M a) (bb : BlueChain M b)
      (ia : ∀ p ∈ I, ∀ i, Red (M.L p (a i))) (ib : ∀ p ∈ I, ∀ j, Red (M.L p (b j)))
      (ab : ∀ i j, Red (M.L (a i) (b j))) (e : M.L (a 0) (b 0) = 1) : PairChains M := by
    have labels (p) (hp : p ∈ I) (i j) :
        M.L p (a i) = 1 ∧ M.L (a i) (b j) = 1 ∧ M.L (b j) p = 1 := by
      have bp := (redTriangle M e (reverseRed M (ia p hp 0)) (reverseRed M (ib p hp 0))).1
      have pa := (redTriangle M bp (reverseRed M (ab i 0)) (ia p hp i)).1
      exact ⟨pa,redTriangle M pa (ib p hp j) (ab i j)⟩
    have ordered {p q} (hp : p ∈ I) (hq : q ∈ I) (pq : M.L p q = 3) : PairChains M :=
      ⟨p,q,a,b,pq,ba,bb,fun i j ↦
        ⟨(labels p hp i j).1,(labels q hq i j).1,(labels p hp i j).2.1,
         (labels p hp i j).2.2,(labels q hq i j).2.2⟩⟩
    obtain ⟨p,q,ne,z⟩ := Finset.card_eq_two.mp c
    have hp : p ∈ I := by simp [z]
    have hq : q ∈ I := by simp [z]
    have nr := sameRed M (ia p hp 0) ((labels p hp 0 0).1.trans (labels q hq 0 0).1.symm)
    have nz := mt (M.eq_zero_iff p q).mp ne
    have bd : M.L p q < 5 := M.lt p q
    unfold Red at nr
    rcases (show M.L p q = 3 ∨ M.L p q = 4 by omega) with v|v
    · exact ordered hp hq v
    exact ordered hq hp (flip M (.inr rfl) v)
  have ix p hp i := f p hp _ (s i)
  have iy p hp j := g p hp _ (w j)
  have xy i j := r _ (s i) _ (w j)
  rcases xy 0 0 with e|e
  · exact go bx by' ix iy xy e
  exact go by' bx iy ix (fun i j ↦ reverseRed M (xy j i))
    (by rw [M.L_conv sound.lawful (x 0) (y 0),e]; rfl)

theorem catalogPairChains {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    PairChains R ∨ ∃ x y a b, HalfGraph R x y a b := by
  rcases catalogPairParts sat root with ⟨_,c,h⟩ | half
  · exact .inl (h.pairChains c)
  exact .inr half

end RACatalog.S0N2.RA79
