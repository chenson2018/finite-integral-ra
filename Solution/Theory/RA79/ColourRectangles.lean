/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Profiles
public import Solution.Theory.RA79.Rectangles
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# A proper three-colouring forces nested red neighbourhoods in 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) {k : X → Fin 3} (proper : ProperThree M k)

include proper in
private theorem wallColours (P : Frame M) {i j : Fin 3} (ij : i ≠ j)
    {A : X → Prop} (block : Block M A)
    (cover : ∀ x, k x = i ∨ A x ∨ P.W x)
    (away : ∀ x, A x → k x ≠ i) (out : ∀ x, P.W x → k x ≠ i)
    (split : (A = P.L ∧ ∀ x, P.H x → k x = i) ∨
      (A = P.H ∧ ∀ x, P.L x → k x = i)) :
    Set.Infinite {x | P.W x ∧ k x = j} := by
  classical
  intro fin
  let E := fin.toFinset
  have ex (x) (w : P.W x) (e : k x = j) : x ∈ E := fin.mem_toFinset.mpr ⟨w,e⟩
  -- If almost all of colour j is in A, a point of the third colour in A
  -- has its missing sign confined to colour i up to finite exceptions.
  have few : Set.Finite {x | A x ∧ k x ≠ j} := by
    apply finiteSide M (B := fun y ↦ k y = i) E
    · rintro x ⟨ax,nj⟩
      obtain ⟨a,ra,miss⟩ := block x ax
      refine ⟨a,ra,fun y xy ↦ or_iff_not_imp_right.mpr fun ni ↦ ?_⟩
      have wy := ((cover y).resolve_left ni).resolve_left (fun ay ↦ miss y ay xy)
      have nx := away x ax
      have diff := proper x y (xy.symm ▸ ra)
      exact ex y wy (by omega)
    · exact fun x hx ↦ ⟨1,.inl rfl,fun y hy e ↦ proper _ _ (.inl e) (hx.trans hy.symm)⟩
  let G := E ∪ few.toFinset
  have ai : IndependentOff M G A := by
    have eq {x} (a : A x) (o : x ∉ G) : k x = j :=
      Classical.byContradiction fun n ↦ o (Finset.mem_union_right _ (few.mem_toFinset.mpr ⟨a,n⟩))
    exact fun _ _ ax ay ox oy r ↦ proper _ _ r ((eq ax ox).trans (eq ay oy).symm)
  have wi : IndependentOff M G P.W := by
    intro x y wx wy ox oy r
    have nx := out x wx
    have ny := out y wy
    have a : k x ≠ j := fun e ↦ ox (Finset.mem_union_left _ (ex x wx e))
    have b : k y ≠ j := fun e ↦ oy (Finset.mem_union_left _ (ex y wy e))
    exact proper _ _ r (by omega)
  have mono {B : X → Prop} (e : ∀ x, B x → k x = i) : IndependentOff M G B :=
    fun _ _ x y _ _ r ↦ proper _ _ r ((e _ x).trans (e _ y).symm)
  rcases split with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact frameObstruction M P G ai (mono h) wi
  · exact frameObstruction M P G (mono h) ai wi

namespace Cut

variable {M}

/-- On one side there is a pure point of colour r targeting j, as well
as a pure point targeting the third colour i. -/
def Pair (c : Cut M k) (u : Bool) (i j r : Fin 3) :=
  i ≠ j ∧ i ≠ r ∧ c.profile u r j ∧ ∃ s, c.profile u s i

variable (c : Cut M k)

include proper in
private theorem pairExists : ∃ u i j r, c.Pair u i j r := by
  have get {u} (h : shapes (c.profile u) (c.profile (!u))) :
      ∃ v i j r, c.Pair v i j r := by
    obtain ⟨i,j,t,ij,it,jt,d⟩ := h
    rcases d with ⟨all,_⟩ | ⟨_,b⟩ | ⟨a,_⟩
    · obtain ⟨r,p⟩ := all j
      by_cases e : i = r
      · exact ⟨u,t,j,r,jt.symm,by rw [← e]; exact it.symm,p,all t⟩
      · exact ⟨u,i,j,r,ij,e,p,all i⟩
    · exact ⟨!u,i,t,j,it,ij,(b j t).mpr (.inr ⟨rfl,rfl⟩),t,(b t i).mpr (.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨u,i,t,j,it,ij,(a j t).mpr ⟨rfl,.inr rfl⟩,j,(a j i).mpr ⟨rfl,.inl rfl⟩⟩
  rcases c.classification proper with a | b
  · exact get (u := false) a
  · exact get (u := true) b

private def dir (u : Bool) : ℕ := if u then 4 else 3

-- The second pure point supplies the return. The first has a blue edge
-- towards the colour of the return middle.
private theorem dataOfPair {u i j r} (p : c.Pair u i j r) :
    ∃ l h w x, Return M c.F l h w ∧ k w = i ∧ k (if u = true then l else h) = i ∧
      Pure M k c.F (if u then h else l) i ∧
      k x = r ∧ x ∉ c.F ∧ Pure M k c.F x j ∧ ∃ t, k t = i ∧ M.L x t = dir u := by
  obtain ⟨ij,_,⟨x,sx,hx,px⟩,_,y,sy,_,py⟩ := p
  have out : x ∉ c.F := by
    intro e
    have t := sx x (c.sub e)
    rw [M.L_self] at t
    cases u <;> simp [Red] at t
  cases u
  · obtain ⟨h,yh,top⟩ := extreme M (.inl rfl) (.inl rfl) y c.G
    have r : Red (M.L y h) := .inl yh
    have hi := (c.lowCross sy py top).mp r
    obtain ⟨w,hw,wy⟩ := middle M (.inl rfl) (reverseRed M r)
    have ret : Return M c.G y h w := ⟨r,hw,wy,sy,top⟩
    have wh := ((c.test y h w ret).resolve_right fun d ↦ exclusive M py d.2.1).1
    have xh := (c.order x h sx top).resolve_left fun e ↦ ij (hi.symm.trans
      ((c.lowCross sx px top).mp e))
    exact ⟨y,h,w,x,⟨r,hw,wy,fun a e ↦ sy a (c.sub e),fun a e ↦ top a (c.sub e)⟩,
      wh.trans hi,hi,py,hx,out,px,h,hi,xh⟩
  · obtain ⟨l,yl,bot⟩ := extreme M (.inl rfl) (.inr rfl) y c.G
    have r : Red (M.L y l) := .inl yl
    have li := (c.highCross sy py bot).mp (reverseRed M r)
    obtain ⟨w,yw,wl⟩ := middle M (.inl rfl) r
    have ret : Return M c.G l y w := ⟨reverseRed M r,yw,wl,bot,sy⟩
    have eq := ((c.test l y w ret).resolve_left fun d ↦ exclusive M py d.2.1).1
    have lx := (c.order l x bot sx).resolve_left fun e ↦ ij (li.symm.trans
      ((c.highCross sx px bot).mp e))
    exact ⟨l,y,w,x,⟨reverseRed M r,yw,wl,fun a e ↦ bot a (c.sub e),fun a e ↦ sy a (c.sub e)⟩,
      eq.trans li,li,py,hx,out,px,l,li,flip M (.inl rfl) lx⟩

include proper in
private theorem recurring [Nonempty X] :
    ∃ u i j r, i ≠ j ∧ i ≠ r ∧ ∀ F : Finset X,
      ∃ l h w x, Return M F l h w ∧ k w = i ∧ k (if u = true then l else h) = i ∧
        Pure M k F (if u = true then h else l) i ∧
        k x = r ∧ x ∉ F ∧ Pure M k F x j ∧ ∃ t, k t = i ∧ M.L x t = dir u := by
  classical
  let D := Bool × Fin 3 × Fin 3 × Fin 3
  let occurs (d : D) (F : Finset X) :=
    ∃ c : Cut M k, F ⊆ c.F ∧ c.Pair d.1 d.2.1 d.2.2.1 d.2.2.2
  have fixed : ∃ d, ∀ F, occurs d F := by
    by_contra! no
    choose bad fail using no
    obtain ⟨c,sub⟩ := cutExists M proper (Finset.univ.biUnion bad)
    obtain ⟨u,i,j,r,p⟩ := c.pairExists proper
    let d : D := (u,i,j,r)
    exact fail d ⟨c,fun _ e ↦ sub (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,e⟩),p⟩
  obtain ⟨⟨u,i,j,r⟩,all⟩ := fixed
  obtain ⟨_,_,p⟩ := all ∅
  refine ⟨u,i,j,r,p.1,p.2.1,fun F ↦ ?_⟩
  obtain ⟨c,sub,hp⟩ := all F
  obtain ⟨l,h,w,x,ret,e,opp,pure,hx,o,px,t⟩ := c.dataOfPair hp
  exact ⟨l,h,w,x,⟨ret.edge,ret.up,ret.down,fun y e ↦ ret.low y (sub e),
    fun y e ↦ ret.high y (sub e)⟩,e,opp,fun y e ↦ pure y (sub e),hx,fun e ↦ o (sub e),
    fun y e ↦ px y (sub e),t⟩

include proper in
theorem nested [Nonempty X] : Nested M := by
  classical
  obtain ⟨u,i,j,r,ij,ir,all⟩ := recurring proper
  choose l h w x ret kw opp pure hx fresh px exit using all
  obtain ⟨P,limit⟩ := frameOfReturns M l h w ret
  let b := dir u
  have blue : b = 3 ∨ b = 4 := by unfold b dir; cases u <;> simp
  -- The forward blue side of the limiting column consists exactly of
  -- colour i. In the reversed orientation it is the other blue side.
  have mono (y) : P.f y = b ↔ k y = i := by
    obtain ⟨F,sub,e⟩ := limit {y}
    have s := Finset.mem_singleton_self y
    rw [← e y s]
    have fy := sub s
    have t := ret F
    have py := pure F y fy
    have other := opp F
    have nr (eq : k y = i) : ¬ Red (M.L y (w F)) :=
      fun a ↦ proper _ _ a (eq.trans (kw F).symm)
    unfold b dir
    cases u
    · constructor
      · intro yw
        apply py.mp
        by_contra no
        have := step M (.inl rfl) yw t.down no
        have := (t.low y fy).resolve_left no
        omega
      · intro eq
        have yh := (t.high y fy).resolve_left fun a ↦ proper _ _ a (eq.trans other.symm)
        exact step M (.inl rfl) yh t.up (nr eq)
    · constructor
      · intro yw
        apply py.mp
        by_contra no
        have := step M (.inr rfl) yw (flip M (.inl rfl) t.up) no
        have := (t.high y fy).resolve_left no
        omega
      · intro eq
        have yl := (t.low y fy).resolve_left fun a ↦ proper _ _ a (eq.trans other.symm)
        exact step M (.inr rfl) yl (flip M (.inl rfl) t.down) (nr eq)
  have out (y) (wy : P.W y) : k y ≠ i := by
    intro eq
    have a := P.fw y wy
    rw [(mono y).mpr eq] at a
    unfold Red at a
    omega
  have inf : Set.Infinite {y | P.W y ∧ k y = j} := by
    have pb := P.blue
    by_cases e : P.b = b
    · have h (y) (a : P.L y) := (mono y).mp ((P.fl y a).trans e)
      refine wallColours M proper P ij P.high (fun y ↦ (P.cover y).imp_left (h y))
        (fun y a n ↦ ?_) out (.inr ⟨rfl,h⟩)
      have := (mono y).mpr n
      have := P.fh y a
      omega
    · have h (y) (a : P.H y) := (mono y).mp ((P.fh y a).trans (by omega))
      refine wallColours M proper P ij P.low (fun y ↦ ?_) (fun y a n ↦ ?_) out (.inl ⟨rfl,h⟩)
      · rcases P.cover y with l | r | w
        · exact .inr (.inl l)
        · exact .inl (h y r)
        · exact .inr (.inr w)
      · exact e ((P.fl y a).symm.trans ((mono y).mpr n))
  refine ⟨P.W,fun y ↦ P.W y ∧ k y = j,P.richW,fun _ h ↦ h.1,inf,fun F ↦ ?_⟩
  refine ⟨x F,fresh F,?_,fun y e p ↦ (px F y e).mpr p.2⟩
  -- A blue edge to colour i puts x on the wall. Otherwise its edge
  -- to a realization of the column would be blue towards that realization.
  obtain ⟨t,kt,xt⟩ := exit F
  obtain ⟨D,_,eq⟩ := limit {x F,t}
  have tw := (eq t (by simp)).trans ((mono t).mpr kt)
  have red : Red (P.f (x F)) := by
    by_contra n
    have ex := eq (x F) (by simp)
    exact ir ((mono (x F)).mp (ex.symm.trans
      (step M blue xt tw (fun a ↦ n (ex ▸ a)))) |>.symm.trans (hx F))
  rcases P.cover (x F) with a | a | a
  · rw [P.fl _ a] at red
    have := P.blue
    unfold Red at red
    omega
  · rw [P.fh _ a] at red
    have := P.blue
    unfold Red at red
    omega
  · exact a

end Cut

/-- If the nested configuration fails, some finite set already needs at
least four colours. The colouring outside that set is unrestricted. -/
theorem fourColours [Nonempty X] (none : ¬ Nested M) :
    ∃ F : Finset X, ∀ k : X → Fin 3, ∃ x ∈ F, ∃ y ∈ F, Red (M.L x y) ∧ k x = k y := by
  exact finiteObstruction M (fun _ proper ↦ none (Cut.nested proper))

/-- Every nonempty saturated network for the catalog algebra contains
nested rectangles or a finite obstruction to a proper three-colouring. -/
theorem catalogColourRectangles {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    Nested R ∨ ∃ F : Finset X, ∀ k : X → Fin 3,
      ∃ x ∈ F, ∃ y ∈ F, Red (R.L x y) ∧ k x = k y := by
  have : Nonempty X := ⟨root⟩
  exact or_iff_not_imp_left.mpr (fourColours _)

end RACatalog.S0N2.RA79
