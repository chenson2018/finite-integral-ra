/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Rectangles
public import Solution.Theory.RA79.Overlaps

/-!
# Choosing returns inside a prescribed partition for 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

variable {M}

private theorem Frame.sideEq (P : Frame M) {a : ℕ} (blue : a = 3 ∨ a = 4) :
    (fun x ↦ P.f x = a) = if P.b = a then P.L else P.H := by
  have b := P.blue
  funext x
  apply propext
  split
  · refine ⟨fun h ↦ ?_,fun l ↦ by have := P.fl x l; omega⟩
    exact (P.cover x).resolve_right (by
      rintro (u | w)
      · have := P.fh x u; omega
      · have r := P.fw x w; unfold Red at r; omega)
  · refine ⟨fun h ↦ ?_,fun u ↦ by have := P.fh x u; omega⟩
    rcases P.cover x with l | u | w
    · have := P.fl x l; omega
    · exact u
    · have r := P.fw x w; unfold Red at r; omega

theorem Frame.colourBlock (P : Frame M) {a : ℕ} (blue : a = 3 ∨ a = 4) :
    Block M (fun x ↦ P.f x = a) := by
  rw [P.sideEq blue]
  split
  · exact P.low
  · exact P.high

theorem Frame.colourRich (P : Frame M) {a : ℕ} (blue : a = 3 ∨ a = 4) :
    Rich M (fun x ↦ P.f x = a) := by
  rw [P.sideEq blue]
  split
  · exact P.richL
  · exact P.richH


/-- Use the same orientation for every partition, including those frames
in which the column is realized from the upper side. -/
def Frame.forward (P : Frame M) : Partition M where
  L x := P.f x = 3
  H x := P.f x = 4
  W := P.W
  cover x := by
    have := P.blue
    rcases P.cover x with l | h | w
    · have := P.fl x l
      omega
    · have := P.fh x h
      omega
    · exact .inr (.inr w)
  cut x y hx hy xy := by
    classical
    change P.f x = 4 at hx
    change P.f y = 3 at hy
    obtain ⟨z,_,e⟩ := P.frequent {x,y}
    have t := M.cyc x z y
    rw [xy,(e x (by simp)).trans hx,(e y (by simp)).trans hy] at t
    contradiction
  low := P.colourBlock (.inl rfl)
  high := P.colourBlock (.inr rfl)
  wall := P.wall


theorem Partition.twoEdges (P : Partition M) [Nonempty X] : TwoEdges M P.W :=
  separatorMatching M P.cover P.low P.high P.cut P.wall

/-- A single finite test forces two disjoint edges completed by the
middle point w itself. The red triangles are cyclic by `redTriangle`. -/
theorem twoPagesTest (M : code.Rep X) [Nonempty X] :
    ∃ F : Finset X, ∀ l h w, Return M F l h w →
      TwoEdges M (fun x ↦ x ∈ F ∧ Red (M.L x w)) := by
  classical
  by_contra! none
  choose l h w ret bad using none
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  obtain ⟨x,y,u,v,wx,wy,wu,wv,edges⟩ := P.forward.twoEdges
  let F : Finset X := {x,y,u,v}
  obtain ⟨D,sub,lab⟩ := hit F
  have inside (z) (hz : z ∈ F) (wz : P.W z) : z ∈ D ∧ Red (M.L z (w D)) :=
    ⟨sub hz,by rw [lab _ hz]; exact P.fw _ wz⟩
  exact bad D ⟨x,y,u,v,inside x (by simp [F]) wx,inside y (by simp [F]) wy,
    inside u (by simp [F]) wu,inside v (by simp [F]) wv,edges⟩

/-- The two labels come from different classes of a middle column.
The first is on a blue side and the second may be red. -/
def DifferentSides (i j : ℕ) := (i = 3 ∨ i = 4) ∧ i ≠ j

theorem Frame.splitSign (P : Frame M) (x : X) {d : ℕ} (rd : Red d) :
    ∃ y z, M.L x y = d ∧ M.L x z = d ∧ DifferentSides (P.f y) (P.f z) := by
  have out : ¬ ∀ y, M.L x y = d → P.W y := fun e ↦ P.forward.noWall x ⟨d,rd,e⟩
  push Not at out
  obtain ⟨y,xy,ny⟩ := out
  have blue : P.f y = 3 ∨ P.f y = 4 := by
    rcases P.forward.cover y with l | h | w
    · exact .inl l
    · exact .inr h
    · exact (ny w).elim
  have n : ¬ ∀ z, M.L x z = d → P.f y = P.f z := by
    intro all
    rcases blue with e | e
    · exact P.forward.noLow x ⟨d,rd,fun z h ↦ (all z h).symm.trans e⟩
    · exact P.forward.noHigh x ⟨d,rd,fun z h ↦ (all z h).symm.trans e⟩
  push Not at n
  obtain ⟨z,xz,nz⟩ := n
  exact ⟨y,z,xy,xz,blue,nz⟩

/-- A uniform finite test for any prescribed point and red sign. -/
private theorem signTest (x : X) {d : ℕ} (rd : Red d) :
    ∃ G : Finset X, ∀ l h w, Return M G l h w →
      ∃ y ∈ G, ∃ z ∈ G, M.L x y = d ∧ M.L x z = d ∧
        DifferentSides (M.L y w) (M.L z w) := by
  classical
  have : Nonempty X := ⟨x⟩
  by_contra! no
  choose l h w r bad using no
  obtain ⟨P,limit⟩ := frameOfReturns M l h w r
  obtain ⟨y,z,xy,xz,split⟩ := P.splitSign x rd
  obtain ⟨G,sub,e⟩ := limit {y,z}
  apply bad G y (sub (by simp)) z (sub (by simp)) xy xz
  rwa [e y (by simp),e z (by simp)]

/-- On one enlarged test, every return splits both signed red
neighbourhoods of every point of the original sample. -/
theorem splitTest (M : code.Rep X) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w →
      ∀ x ∈ F, ∀ d, Red d → ∃ y ∈ G, ∃ z ∈ G, M.L x y = d ∧ M.L x z = d ∧
        DifferentSides (M.L y w) (M.L z w) := by
  classical
  choose A a using fun x : X ↦ signTest (M := M) x (.inl rfl)
  choose B b using fun x : X ↦ signTest (M := M) x (.inr rfl)
  let G := F ∪ F.biUnion A ∪ F.biUnion B
  refine ⟨G,fun x hx ↦ by simp [G,hx],fun l h w ret x hx d rd ↦ ?_⟩
  have sub {T : Finset X} (s : T ⊆ G) : Return M T l h w :=
    ⟨ret.edge,ret.up,ret.down,fun u e ↦ ret.low u (s e),fun u e ↦ ret.high u (s e)⟩
  have small : ∃ T : Finset X, T ⊆ G ∧ ∃ y ∈ T, ∃ z ∈ T, M.L x y = d ∧
      M.L x z = d ∧ DifferentSides (M.L y w) (M.L z w) := by
    rcases rd with rfl | rfl
    · have inc : A x ⊆ G := fun t ht ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x,hx,ht⟩))
      exact ⟨_,inc,a x l h w (sub inc)⟩
    · have inc : B x ⊆ G := fun t ht ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x,hx,ht⟩)
      exact ⟨_,inc,b x l h w (sub inc)⟩
  obtain ⟨T,s,y,ty,z,tz,p⟩ := small
  exact ⟨y,s ty,z,s tz,p⟩

/-- A point below the middle on the test sees the low extreme in red.
The dual statement holds above the middle. -/
theorem Return.sides {G : Finset X} {l h w y : X}
    (r : Return M G l h w) (gy : y ∈ G) :
    (M.L y w = 3 → Red (M.L y l)) ∧ (M.L y w = 4 → Red (M.L y h)) := by
  constructor
  · intro e
    by_contra n
    have yl := step M (.inl rfl) e r.down n
    have := (r.low y gy).resolve_left n
    omega
  · intro e
    by_contra n
    have yh := step M (.inr rfl) e (flip M (.inl rfl) r.up) n
    have := (r.high y gy).resolve_left n
    omega

/-- On the enlarged test, any old red contact with one role gives
neighbours of that same sign seeing each of the two other roles in red. -/
theorem roleContacts (M : code.Rep X) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w → ∀ x ∈ F,
      let meets := fun u v ↦ ∃ y ∈ G, M.L x y = M.L x u ∧ Red (M.L y v)
      (Red (M.L x l) → meets l h ∧ meets l w) ∧
      (Red (M.L x h) → meets h l ∧ meets h w) ∧
      (Red (M.L x w) → meets w l ∧ meets w h) := by
  obtain ⟨G,s,t⟩ := splitTest M F
  refine ⟨G,s,fun l h w r x fx ↦ ?_⟩
  have cover (y) (gy : y ∈ G) : Red (M.L y w) ∨ M.L y w = 3 ∨ M.L y w = 4 := by
    have lt : M.L y w < 5 := M.lt _ _
    have nz : M.L y w ≠ 0 := by
      intro e
      have top := r.high y gy
      rw [(M.eq_zero_iff _ _).mp e,flip M (.inl rfl) r.up] at top
      unfold Red at top
      omega
    unfold Red
    omega
  have skip (u) (ru : Red (M.L x u)) (y) (xy : M.L x y = M.L x u) :
      ¬ Red (M.L y u) := comparable M ru xy rfl
  constructor
  · intro p
    obtain ⟨y,gy,z,gz,xy,xz,d,ne⟩ := t l h w r x fx _ p
    have y4 := d.resolve_left fun e ↦ skip l p y xy ((r.sides gy).1 e)
    have zw := (cover z gz).resolve_right fun a ↦ skip l p z xz
      ((r.sides gz).1 (a.resolve_right (fun e ↦ ne (y4.trans e.symm))))
    exact ⟨⟨y,gy,xy,(r.sides gy).2 y4⟩,z,gz,xz,zw⟩
  constructor
  · intro p
    obtain ⟨y,gy,z,gz,xy,xz,d,ne⟩ := t l h w r x fx _ p
    have y3 := d.resolve_right fun e ↦ skip h p y xy ((r.sides gy).2 e)
    have zw := (cover z gz).resolve_right fun a ↦ skip h p z xz
      ((r.sides gz).2 (a.resolve_left (fun e ↦ ne (y3.trans e.symm))))
    exact ⟨⟨y,gy,xy,(r.sides gy).1 y3⟩,z,gz,xz,zw⟩
  intro p
  obtain ⟨y,gy,z,gz,xy,xz,d,ne⟩ := t l h w r x fx _ p
  have e := (cover z gz).resolve_left (skip w p z xz)
  rcases d with y3 | y4
  · have z4 := e.resolve_left fun v ↦ ne (y3.trans v.symm)
    exact ⟨⟨y,gy,xy,(r.sides gy).1 y3⟩,z,gz,xz,(r.sides gz).2 z4⟩
  · have z3 := e.resolve_right fun v ↦ ne (y4.trans v.symm)
    exact ⟨⟨z,gz,xz,(r.sides gz).1 z3⟩,y,gy,xy,(r.sides gy).2 y4⟩

/-- If every red triangle has a private edge, a page of the two
extremes in the original sample must be their only page anywhere. -/
theorem privateReturn (priv : PrivateTriangles M) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w →
      ∀ x ∈ F, Page M l h x → Private M l h x := by
  obtain ⟨G,s,t⟩ := roleContacts M F
  refine ⟨G,s,fun l h w r x fx p ↦ ?_⟩
  have a := reverseRed M p.1
  have b := reverseRed M p.2
  have q := t l h w r x fx
  rcases priv l h x r.edge p with e | e | e
  · exact e
  · obtain ⟨y,gy,xy,yl⟩ := (q.2.1 b).1
    have eq := e y ⟨reverseRed M yl,xy.symm ▸ b⟩
    have hi := r.high y gy
    rw [eq,M.L_self] at hi
    unfold Red at hi
    omega
  · obtain ⟨y,gy,xy,yh⟩ := (q.1 a).1
    have eq := e y ⟨reverseRed M yh,xy.symm ▸ a⟩
    have lo := r.low y gy
    rw [eq,M.L_self] at lo
    unfold Red at lo
    omega

theorem catalogSplitTest {N : AtomicNetwork ra79 X} (sat : N.Saturated) (F : Finset X) :
    let R := sound.repOfNetwork sat
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return R G l h w →
      ∀ x ∈ F, ∀ d, Red d → ∃ y ∈ G, ∃ z ∈ G, R.L x y = d ∧ R.L x z = d ∧
        DifferentSides (R.L y w) (R.L z w) :=
  splitTest _ F

namespace Partition

variable (P : Partition M)

/-- Each partition admits arbitrarily low points in its lower class.
Take a high neighbour of the missing sign there. It belongs either to H
or to the separating class. -/
theorem aligned [Nonempty X] (F : Finset X) :
    ∃ l h w, Return M F l h w ∧ P.L l ∧
      ((P.H h ∧ P.W w) ∨ (P.W h ∧ P.W w) ∨ (P.W h ∧ P.L w)) := by
  obtain ⟨l,_,ll,_,_,bot,_⟩ := P.extremes F
  obtain ⟨b,rb,absent⟩ := P.low l ll
  obtain ⟨h,lh,top⟩ := extreme M rb (.inl rfl) l F
  have r : Red (M.L l h) := lh.symm ▸ rb
  obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M r)
  refine ⟨l,h,w,⟨r,hw,wl,bot,top⟩,ll,?_⟩
  have d := (P.cover w).imp_right fun a ↦ a.resolve_left (fun t ↦ P.cut w l t ll wl)
  rcases (P.cover h).resolve_left (fun t ↦ absent h t lh) with hh | wh
  · exact .inl ⟨hh,d.resolve_left fun t ↦ P.cut h w hh t hw⟩
  · exact .inr (d.symm.imp (And.intro wh) (And.intro wh))

/-- The successor partition has common red neighbours for each of its
classes, in specified classes of the old partition. -/
def Follows (Q : Partition M) :=
  RichIn M Q.L P.L ∧
    ((RichIn M Q.H P.H ∧ RichIn M Q.W P.W) ∨
     (RichIn M Q.H P.W ∧ RichIn M Q.W P.W) ∨
     (RichIn M Q.H P.W ∧ RichIn M Q.W P.L ∧ ∀ x, Q.L x → ¬ P.H x))

theorem successor [Nonempty X] : ∃ Q : Frame M, P.Follows Q.forward := by
  classical
  choose l h w ret old cases' using P.aligned
  obtain ⟨Q,lim⟩ := frameOfReturns M l h w ret
  refine ⟨Q,?_⟩
  let fits (F D : Finset X) := F ⊆ D ∧ ∀ x ∈ F, M.L x (w D) = Q.f x
  have low (F D) (t : fits F D) : l D ∉ F ∧ ∀ x ∈ F, Q.forward.L x → Red (M.L x (l D)) := by
    constructor
    · intro a
      have z := (ret D).low _ (t.1 a)
      rw [M.L_self] at z
      unfold Red at z
      omega
    intro x fx q
    by_contra n
    have := step M (.inl rfl) ((t.2 x fx).trans q) (ret D).down n
    have := ((ret D).low x (t.1 fx)).resolve_left n
    omega
  have high (F D) (t : fits F D) : h D ∉ F ∧ ∀ x ∈ F, Q.forward.H x → Red (M.L x (h D)) := by
    constructor
    · intro a
      have z := (ret D).high _ (t.1 a)
      rw [M.L_self] at z
      unfold Red at z
      omega
    intro x fx q
    by_contra n
    have := step M (.inr rfl) ((t.2 x fx).trans q) (flip M (.inl rfl) (ret D).up) n
    have := ((ret D).high x (t.1 fx)).resolve_left n
    omega
  have mid (F D) (t : fits F D) : w D ∉ F ∧ ∀ x ∈ F, Q.forward.W x → Red (M.L x (w D)) := by
    refine ⟨fun a ↦ ?_,fun x fx q ↦ by rw [t.2 x fx]; exact Q.fw _ q⟩
    have z := (ret D).high _ (t.1 a)
    rw [flip M (.inl rfl) (ret D).up] at z
    unfold Red at z
    omega
  refine ⟨fun F ↦ ?_,?_⟩
  · obtain ⟨D,t⟩ := lim F
    exact ⟨_,(low F D t).1,old D,(low F D t).2⟩
  let often (A : Finset X → Prop) := ∀ F, ∃ D, fits F D ∧ A D
  have alt : often (fun D ↦ P.H (h D) ∧ P.W (w D)) ∨
      often (fun D ↦ P.W (h D) ∧ P.W (w D)) ∨ often (fun D ↦ P.W (h D) ∧ P.L (w D)) := by
    unfold often
    by_contra! n
    obtain ⟨⟨F,a⟩,⟨G,b⟩,H,c⟩ := n
    obtain ⟨D,s,e⟩ := lim (F ∪ G ∪ H)
    have sub {S} (u : S ⊆ F ∪ G ∪ H) : fits S D := ⟨u.trans s,fun x t ↦ e x (u t)⟩
    rcases cases' D with p | p | p
    · exact a D (sub (by intro x t; simp [t])) p.1 p.2
    · exact b D (sub (by intro x t; simp [t])) p.1 p.2
    · exact c D (sub Finset.subset_union_right) p.1 p.2
  have pair {A B : X → Prop} (o : often (fun D ↦ A (h D) ∧ B (w D))) :
      RichIn M Q.forward.H A ∧ RichIn M Q.forward.W B := by
    constructor <;> intro F <;> obtain ⟨D,t,a,b⟩ := o F
    · exact ⟨_,(high F D t).1,a,(high F D t).2⟩
    · exact ⟨_,(mid F D t).1,b,(mid F D t).2⟩
  rcases alt with p | p | p
  · exact .inl (pair p)
  · exact .inr (.inl (pair p))
  · refine .inr (.inr ⟨(pair p).1,(pair p).2,fun x q hx ↦ ?_⟩)
    obtain ⟨D,t,_,a⟩ := p {x}
    exact P.cut x _ hx a ((t.2 x (Finset.mem_singleton_self _)).trans q)

end Partition

end RACatalog.S0N2.RA79
