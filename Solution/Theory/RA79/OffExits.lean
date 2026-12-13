/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.OffExtremes
public import Solution.Theory.RA79.OffRows
public import Solution.Theory.RA79.Overlaps
import Solution.Theory.RA79.Star
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Blue contacts with target colours off one vertex of 79₈₃ -/

@[expose] public section

namespace RACatalog.S0N2.RA79.OffPoint

open Cslib.RelationAlgebra Filter

variable {X : Type*} {M : code.Rep X} {e : X} {k : X → Fin 3} {u : Bool} {i j r : Fin 3}
  {x y z : X} (c : Cut M e k)

abbrev flow (u : Bool) : ℕ := if u then 4 else 3

theorem blue (u : Bool) : flow u = 3 ∨ flow u = 4 := by cases u <;> simp [flow]

theorem back (e : M.L x y = flow u) : M.L y x = flow (!u) := by
  rw [flip M (blue u) e]
  cases u <;> rfl

def Exits (M : code.Rep X) (e : X) (k : X → Fin 3) (u : Bool) (i : Fin 3) (x : X) :=
  k x ≠ i ∧ x ≠ e ∧ ∃ y, y ≠ e ∧ k y = i ∧ M.L x y = flow u

variable (proper : OffPoint M e k)

include proper in
theorem eitherExit (ox : x ≠ e) (xi : k x ≠ i) (xj : k x ≠ j) (ij : i ≠ j) (u : Bool) :
    Exits M e k u i x ∨ Exits M e k u j x := by
  have singleton : Block M (fun z ↦ z = e) := by
    rintro z rfl
    refine ⟨1,.inl rfl,?_⟩
    rintro w rfl
    simp [M.L_self]
  obtain ⟨y,xy,oy⟩ := blueOutside M (blue u) singleton x
  change y ≠ e at oy
  have exitTo {t} (ot : t ≠ e) (xt : M.L x t = flow u) (ne : k t ≠ k x) :
      Exits M e k u i x ∨ Exits M e k u j x := by
    by_cases ti : k t = i
    · exact .inl ⟨xi,ox,t,ot,ti,xt⟩
    · exact .inr ⟨xj,ox,t,ot,by omega,xt⟩
  by_cases h : k y = k x
  · have ne : y ≠ x := by
      rintro rfl
      rw [M.L_self] at xy
      have := blue u
      omega
    obtain ⟨v,yv,xv⟩ := bracket M (.inl rfl) (blue u) ne
    obtain ⟨w,yw,xw⟩ := bracket M (.inr rfl) (blue u) ne
    by_cases ov : v = e
    · have ow : w ≠ e := by rintro rfl; rw [ov] at yv; omega
      exact exitTo ow xw fun q ↦ proper oy ow (.inr yw) (h.trans q.symm)
    · exact exitTo ov xv fun q ↦ proper oy ov (.inl yv) (h.trans q.symm)
  exact exitTo oy xy h

include proper in
theorem eitherWay (u : Bool) (ox : x ≠ e) (xi : k x ≠ i) :
    Exits M e k u i x ∨ Exits M e k (!u) i x := by
  obtain ⟨y,oy,hy,n⟩ := proper.blueContact ox xi
  have nz : M.L x y ≠ 0 := fun h ↦ xi ((congrArg k ((M.eq_zero_iff _ _).mp h)).trans hy)
  have lt : M.L x y < 5 := M.lt _ _
  unfold Red at n
  have h : M.L x y = flow u ∨ M.L x y = flow (!u) := by
    cases u <;> simp [flow] <;> omega
  exact h.imp (fun a ↦ ⟨xi,ox,y,oy,hy,a⟩) (fun a ↦ ⟨xi,ox,y,oy,hy,a⟩)

include proper in
/-- At least one ordinary colour sees both red signs from the exception. -/
theorem sharedSign :
    ∃ a b, a ≠ e ∧ b ≠ e ∧ k a = k b ∧ M.L e a = 1 ∧ M.L e b = 2 := by
  let C (i : Fin 3) (x : X) := x ≠ e ∧ k x = i
  have ind (i) : Independent M (C i) :=
    fun _ _ u v r ↦ proper u.1 v.1 r (u.2.trans v.2.symm)
  have pick (i : Fin 3) (d : ℕ) (rd : Red d) :
      ∃ x, x ≠ e ∧ k x ≠ i ∧ M.L e x = d := by
    by_contra! no
    obtain ⟨j,t,cov⟩ := (show ∀ i : Fin 3, ∃ j t, ∀ u, u = i ∨ u = j ∨ u = t by decide) i
    refine signCover M (x := e) rd (ind i) (ind j) (ind t) ?_ ?_
    · intro y f
      have oy : y ≠ e := by
        rintro rfl
        rw [M.L_self] at f
        unfold Red at rd
        omega
      exact ⟨oy,of_not_not fun n ↦ no y oy n f⟩
    · intro y oy
      rcases cov (k y) with h | h | h
      · exact .inl ⟨oy,h⟩
      · exact .inr (.inl ⟨oy,h⟩)
      · exact .inr (.inr ⟨oy,h⟩)
  obtain ⟨a,oa,_,ea⟩ := pick 0 1 (.inl rfl)
  obtain ⟨b,ob,ba,eb⟩ := pick (k a) 1 (.inl rfl)
  obtain ⟨v,ov,_,ev⟩ := pick 0 2 (.inr rfl)
  obtain ⟨w,ow,wv,ew⟩ := pick (k v) 2 (.inr rfl)
  by_cases av : k a = k v
  · exact ⟨a,v,oa,ov,av,ea,ev⟩
  by_cases aw : k a = k w
  · exact ⟨a,w,oa,ow,aw,ea,ew⟩
  by_cases bv : k b = k v
  · exact ⟨b,v,ob,ov,bv,eb,ev⟩
  exact ⟨b,w,ob,ow,by omega,eb,ew⟩

include proper in
/-- A blue path of colours i,j,i forces the first vertex to be red to e. -/
theorem alternation (bi : Block M (Exits M e k u i)) (bj : Block M (Exits M e k u j))
    (ox : x ≠ e) (hx : k x = i) (hy : k y = j) (xy : M.L x y = flow u)
    (ey : Exits M e k u i y) : Red (M.L x e) := by
  have ij : i ≠ j := by have := ey.1; omega
  have ex : Exits M e k u j x := ⟨by omega,ox,y,ey.2.1,hy,xy⟩
  obtain ⟨a,ra,ma⟩ := bj x ex
  obtain ⟨b,rb,mb⟩ := bi y ey
  have ne : x ≠ y := fun h ↦ ij (hx.symm.trans ((congrArg k h).trans hy))
  obtain ⟨t,xt,yt⟩ := Deletion.both ra rb ne (by rw [xy]; have := blue u; unfold Red; omega)
  by_cases ot : t = e
  · exact ot ▸ (show Red (M.L x t) from xt.symm ▸ ra)
  have nx := proper ox ot (xt.symm ▸ ra)
  have ny := proper ey.2.1 ot (yt.symm ▸ rb)
  exact (ma t ((eitherExit proper ot (by omega) (by omega) ij u).resolve_left
    fun h ↦ mb t h yt) xt).elim

namespace Cut

theorem orderSide (sx : c.Side u x) (sy : c.Side (!u) y) :
    Red (M.L x y) ∨ M.L x y = flow u := by
  cases u
  · exact c.order x y sx sy
  · exact (c.order y x sy sx).imp (reverseRed M) (flip M (.inl rfl))

theorem isolated (sx : c.Side u x) (p : Pure M k c.F x i) :
    Isolated M e k i (flow u) x := by
  cases u
  · exact c.low x i sx p
  · exact c.high x i sx p

theorem neighbour (u : Bool) (x : X) {a : ℕ} (ra : Red a) :
    ∃ y, c.Side u y ∧ M.L x y = a := by
  obtain ⟨y,e,s⟩ := extreme M ra (show (if u then 3 else 4) = 3 ∨
    (if u then 3 else 4) = 4 by cases u <;> simp) x c.G
  exact ⟨y,s,e⟩

def Stable := ∀ u i j, c.profile u i j → ∀ F : Finset X,
  ∃ d : Cut M e k, (∀ ⦃x⦄, x ∈ F → x ≠ e → x ∈ d.F) ∧ d.profile u i j

theorem stableExists (proper : OffPoint M e k) (two : Two M e k) : ∃ c : Cut M e k, c.Stable := by
  classical
  let D := Bool × Fin 3 × Fin 3
  let occurs (t : D) (F : Finset X) :=
    ∃ c : Cut M e k, (∀ ⦃x⦄, x ∈ F → x ≠ e → x ∈ c.F) ∧ c.profile t.1 t.2.1 t.2.2
  have pick (t) : ∃ F, occurs t F → ∀ G, occurs t G := by
    by_cases e : ∀ G, occurs t G
    · exact ⟨∅,fun _ ↦ e⟩
    push Not at e
    obtain ⟨F,h⟩ := e
    exact ⟨F,fun o ↦ (h o).elim⟩
  choose bad h using pick
  obtain ⟨d,sub,_⟩ := cutExists proper two (Finset.univ.biUnion bad)
  exact ⟨d,fun v a b p ↦ h (v,a,b) ⟨d,fun _ e ↦ sub
    (Finset.mem_biUnion.mpr ⟨(v,a,b),Finset.mem_univ _,e⟩),p⟩⟩

theorem pureExit (p : c.profile u r i) (ij : i ≠ j) :
    ∃ x, c.Side u x ∧ k x = r ∧ Pure M k c.F x i ∧
      ∀ y ∈ c.F, k y = j → M.L x y = flow u := by
  obtain ⟨x,s,h,q⟩ := p
  refine ⟨x,s,h,q,fun y fy e ↦ ?_⟩
  have a := (s y (c.sub fy)).resolve_left fun b ↦ ij (((q y fy).mp b).symm.trans e)
  cases u
  · exact flip M (.inr rfl) a
  · exact flip M (.inl rfl) a

theorem mixedPoint (p : c.profile u r i) :
    ∃ y, c.Side (!u) y ∧ k y = i ∧ Mixed M k c.F y := by
  obtain ⟨x,s,_,q⟩ := p
  obtain ⟨y,t,e⟩ := c.neighbour (!u) x (.inl rfl)
  exact ⟨y,t,(c.pureLink s t q).mp (.inl e),
    (((c.link s t).mp (.inl e)).resolve_right (fun b ↦ exclusive M q b.1)).1⟩

include proper in
private theorem returnPoint (p : c.profile u r i) :
    ∃ l w, c.Side u l ∧ k l = r ∧ Pure M k c.F l i ∧ M.L w l = flow u ∧
      ∀ y ∈ c.F, M.L y w = flow u ↔ k y = i := by
  obtain ⟨l,lo,kl,q⟩ := p
  obtain ⟨h,hi,lh⟩ := c.neighbour (!u) l (.inl rfl)
  have red : Red (M.L l h) := .inl lh
  have ch := (c.pureLink lo hi q).mp red
  obtain ⟨w,hw,wl⟩ := middle M (blue u) (reverseRed M red)
  have cw : k w = i := by
    cases u
    · exact (((c.test l h w ⟨red,hw,wl,lo,hi⟩).resolve_right
        fun b ↦ exclusive M q b.2.1).1).trans ch
    · exact (((c.test h l w ⟨reverseRed M red,flip M (.inr rfl) wl,
        flip M (.inr rfl) hw,hi,lo⟩).resolve_left fun b ↦ exclusive M q b.2.1).1).trans ch
  have ow : w ≠ e := by
    cases u
    · exact (return_ne c.mem (show Return M c.G l h w from ⟨red,hw,wl,lo,hi⟩)).2.2
    · exact (return_ne c.mem (show Return M c.G h l w from
        ⟨reverseRed M red,flip M (.inr rfl) wl,flip M (.inr rfl) hw,hi,lo⟩)).2.2
  refine ⟨l,w,lo,kl,q,wl,fun y fy ↦ ⟨fun yw ↦ ?_,fun eq ↦ ?_⟩⟩
  · apply (q y fy).mp
    by_contra no
    have a := step M (blue u) yw wl no
    have b := (lo y (c.sub fy)).resolve_left no
    cases u <;> simp [flow] at a b <;> omega
  · have a := (hi y (c.sub fy)).resolve_left fun t ↦
      proper (c.ordinary fy) (c.side_ne hi) t (eq.trans ch.symm)
    exact step M (blue u) (by cases u <;> exact a) hw fun t ↦
      proper (c.ordinary fy) ow t (eq.trans cw.symm)

private theorem blockOfTests {P : X → Prop}
    (all : ∀ F : Finset X, ∃ w, ∀ x ∈ F, P x → Red (M.L x w)) : Block M P := by
  classical
  choose w h using all
  exact limitBlock M (f := atTop) w fun x p ↦
    (eventually_ge_atTop {x}).mono fun _ e ↦ h _ _ (e (Finset.mem_singleton_self _)) p

include proper in
private theorem exitTest (s : c.Stable) (p : c.profile u r i) (F : Finset X) :
    ∃ (d : Cut M e k) (l w : X), d.Side u l ∧ k l = r ∧ Pure M k d.F l i ∧ M.L w l = flow u ∧
      (∀ x ∈ F, x ≠ e → k x = i → M.L x w = flow u) ∧
      ∀ x ∈ F, Exits M e k u i x → Red (M.L x w) := by
  classical
  have pick (x) : ∃ y, Exits M e k u i x → y ≠ e ∧ k y = i ∧ M.L x y = flow u := by
    by_cases e : Exits M e k u i x
    · obtain ⟨y,h⟩ := e.2.2
      exact ⟨y,fun _ ↦ h⟩
    · exact ⟨x,fun t ↦ (e t).elim⟩
  choose y edge using pick
  obtain ⟨d,sub,f⟩ := s _ _ _ p (F ∪ F.image y)
  obtain ⟨l,w,sl,kl,q,wl,eq⟩ := d.returnPoint proper f
  refine ⟨d,l,w,sl,kl,q,wl,fun x fx ox ↦ (eq _ (sub (Finset.mem_union_left _ fx) ox)).mpr,
    fun x fx ex ↦ ?_⟩
  obtain ⟨oy,ky,xy⟩ := edge x ex
  have yw := (eq _ (sub (Finset.mem_union_right _ (Finset.mem_image_of_mem y fx)) oy)).mpr ky
  by_contra nr
  exact ex.1 ((eq x (sub (Finset.mem_union_left _ fx) ex.2.1)).mp (step M (blue u) xy yw nr))

include proper in
theorem exitBlock (s : c.Stable) (p : c.profile u r i) : Block M (Exits M e k u i) := by
  apply blockOfTests
  intro F
  obtain ⟨_,_,w,_,_,_,_,_,h⟩ := c.exitTest proper s p F
  exact ⟨w,h⟩

include proper in
/-- Extend the exit block to e when it has an exit and every pure
point of the chosen profile sends blue to e. -/
theorem exitBlockWith (s : c.Stable) (p : c.profile u r i)
    (extra : ∀ (d : Cut M e k) (l : X), d.Side u l → k l = r → Pure M k d.F l i →
      M.L l e = flow u) (oz : z ≠ e) (hz : k z = i) (ez : M.L e z = flow u) :
    Block M (fun x ↦ Exits M e k u i x ∨ x = e) := by
  classical
  apply blockOfTests
  intro F
  obtain ⟨d,l,w,sl,kl,q,wl,out,h⟩ := c.exitTest proper s p (insert z F)
  refine ⟨w,fun x fx hx ↦ ?_⟩
  rcases hx with ex | rfl
  · exact h x (Finset.mem_insert_of_mem fx) ex
  · by_contra nr
    have ew := step M (blue u) ez (out z (Finset.mem_insert_self _ _) oz hz) nr
    exact Deletion.tri (blue u) ew wl (extra d l sl kl q)

theorem barrierBlock (s : c.Stable) (p : c.profile u r i) :
    Block M (Barrier M e k i (flow u)) := by
  apply blockOfTests
  intro F
  obtain ⟨d,sub,f⟩ := s _ _ _ p F
  obtain ⟨h,hi,ch,_⟩ := d.mixedPoint f
  refine ⟨h,fun x fx b ↦ (hi x (d.sub (sub fx b.2.1))).resolve_right ?_⟩
  cases u <;> exact b.2.2 h (d.side_ne hi) ch


include proper in
theorem barrierExists (s : c.Stable) (p : c.profile u r i) (ji : j ≠ i) :
    ∃ x, k x = j ∧ Barrier M e k i (flow u) x := by
  let B := Barrier M e k i (flow u)
  let E := Exits M e k u i
  let A (x : X) := x ≠ e ∧ k x = i
  let W (x : X) := E x ∨ x = e
  have cov (x) : A x ∨ B x ∨ W x := by
    by_cases ox : x = e
    · exact .inr (.inr (.inr ox))
    by_cases h : k x = i
    · exact .inl ⟨ox,h⟩
    exact .inr (or_iff_not_imp_right.mpr fun n ↦
      ⟨h,ox,fun y oy f a ↦ n (.inl ⟨h,ox,y,oy,f,a⟩)⟩)
  have edge : ∃ x y, W x ∧ W y ∧ x ≠ e ∧ y ≠ e ∧ Red (M.L x y) := by
    have b := c.barrierBlock s p
    have m := proper.mono i
    rcases blue u with f | f
    · exact separatorAway M cov m b
        (fun x y bx hy h ↦ bx.2.2 y hy.1 hy.2 (h.trans f.symm)) e
    · have rev (x) : B x ∨ A x ∨ W x := by specialize cov x; tauto
      exact separatorAway M rev b m (fun x y hx by' h ↦
        by'.2.2 x hx.1 hx.2 ((flip M (.inl rfl) h).trans f.symm)) e
  obtain ⟨x,y,wx,wy,ox,oy,xy⟩ := edge
  have pick : ∃ z, E z ∧ k z ≠ j := by
    by_cases a : k x = j
    · exact ⟨y,wy.resolve_right oy,fun b ↦ proper ox oy xy (a.trans b.symm)⟩
    · exact ⟨x,wx.resolve_right ox,a⟩
  obtain ⟨z,ez,n⟩ := pick
  obtain ⟨a,ra,miss⟩ := c.exitBlock proper s p z ez
  obtain ⟨w,ow,hw,f⟩ := proper.signed ez.2.1 n ra
  exact ⟨w,hw,((cov w).resolve_left fun h ↦ ji (hw.symm.trans h.2)).resolve_right
    fun q ↦ miss w (q.resolve_right ow) f⟩

variable (s : c.Stable)

theorem mixedExit (p : c.profile u r j) (sx : c.Side u x)
    (mx : Mixed M k c.F x) (n : k x ≠ j) : Exits M e k u j x := by
  obtain ⟨y,sy,hy,my⟩ := c.mixedPoint p
  refine ⟨n,c.side_ne sx,y,c.side_ne sy,hy,(c.orderSide sx sy).resolve_left fun e ↦ ?_⟩
  rcases (c.link sx sy).mp e with a | a
  · exact exclusive M a.2 mx
  · exact exclusive M a.2 my

theorem kind (sx : c.Side u x) :
    (∃ i, c.profile u (k x) i ∧ Pure M k c.F x i) ∨
    (Mixed M k c.F x ∧ ∃ r, c.profile (!u) r (k x)) := by
  obtain ⟨y,sy,e⟩ := c.neighbour (!u) x (.inl rfl)
  rcases (c.link sx sy).mp (.inl e) with ⟨_,p⟩ | ⟨m,p⟩
  · exact .inl ⟨_,⟨_,sx,rfl,p⟩,p⟩
  · exact .inr ⟨m,_,_,sy,rfl,p⟩

include proper s in
-- A point of colour r without an exit to i cannot have a red contact
-- with a pure point targeting i. Its two signed contacts on this side
-- must both be mixed points of colour i, hence both exit to j.
theorem notThree (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (low : ∀ x y, c.profile u x y ↔ (x = j ∧ y = i) ∨ (x = r ∧ y = j))
    (high : ∀ x y, c.profile (!u) x y ↔ x = r ∧ y = i) : False := by
  have pi := (low j i).mpr (.inl ⟨rfl,rfl⟩)
  have pj := (low r j).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨z,hz,b⟩ := c.barrierExists proper s pi ir.symm
  have ez := (eitherExit proper b.2.1 b.1 (by omega) ij u).resolve_left
    fun ⟨_,_,t,ot,ht,f⟩ ↦ b.2.2 t ot ht f
  obtain ⟨a,ra,miss⟩ := c.exitBlock proper s pj z ez
  obtain ⟨x,sx,zx⟩ := c.neighbour u z ra
  have red : Red (M.L z x) := zx.symm ▸ ra
  have n := proper b.2.1 (c.side_ne sx) red
  rcases c.kind sx with ⟨t,p,q⟩ | ⟨mx,t,p⟩
  · rcases (low _ _).mp p with ⟨_,rfl⟩ | ⟨e,_⟩
    · exact (c.isolated sx q).2 z b (reverseRed M red)
    · exact n (hz.trans e.symm)
  · have eq := ((high _ _).mp p).2
    exact miss x (c.mixedExit pj sx mx (by omega)) zx

include proper s in
/-- Test the pure point against both signs from e in its target colour.
It cannot be red to e, contradicting the forced alternating path. -/
theorem notAll (u : Bool) (all : ∀ t, ∃ a, c.profile u a t) : False := by
  classical
  obtain ⟨a,b,oa,ob,ab,ea,eb⟩ := sharedSign proper
  obtain ⟨r,p⟩ := all (k a)
  have rn : r ≠ k a := by rintro rfl; exact c.irreflexive proper _ _ p
  obtain ⟨i,ir,ia⟩ := (show ∀ r j : Fin 3, ∃ i, i ≠ r ∧ i ≠ j by decide) r (k a)
  obtain ⟨_,pr⟩ := all r
  obtain ⟨_,pi⟩ := all i
  obtain ⟨y,hy,h⟩ := c.barrierExists proper s p ia
  have ey := (eitherExit proper h.2.1 (by omega) (by omega) rn u).resolve_right
    fun ⟨_,_,t,ot,ht,f⟩ ↦ h.2.2 t ot ht f
  obtain ⟨d,sub,f⟩ := s _ _ _ p {a,b,y}
  obtain ⟨x,sx,hx,q,out⟩ := d.pureExit f ia.symm
  have xe := alternation proper (c.exitBlock proper s pr) (c.exitBlock proper s pi)
    (d.side_ne sx) hx hy (out y (sub (by simp) h.2.1) hy) ey
  rcases reverseRed M xe with ex | ex
  · exact comparable M (.inl rfl) ea ex ((q a (sub (by simp) oa)).mpr rfl)
  · exact comparable M (.inr rfl) eb ex ((q b (sub (by simp) ob)).mpr ab.symm)

end Cut
end RACatalog.S0N2.RA79.OffPoint
