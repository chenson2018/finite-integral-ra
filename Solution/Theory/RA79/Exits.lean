/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Profiles
public import Solution.Theory.RA79.Overlaps
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Blue contacts with target colours in 79₈₃

Orient blue from one side of a cut towards the other. If pure points
target colour i over arbitrarily large tests, the other two colours split
into two blocks according to whether they have a blue exit into i.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Cut

open Cslib.RelationAlgebra Filter

variable {X : Type*} {M : code.Rep X} {k : X → Fin 3} {u : Bool} {i j r : Fin 3}
  {x y z : X} (c : Cut M k)

abbrev flow (u : Bool) : ℕ := if u then 4 else 3

theorem blue (u : Bool) : flow u = 3 ∨ flow u = 4 := by cases u <;> simp [flow]

theorem back (e : M.L x y = flow u) : M.L y x = flow (!u) := by
  rw [flip M (blue u) e]
  cases u <;> rfl

theorem orderSide (sx : c.Side u x) (sy : c.Side (!u) y) :
    Red (M.L x y) ∨ M.L x y = flow u := by
  cases u
  · exact c.order x y sx sy
  · exact (c.order y x sy sx).imp (reverseRed M) (flip M (.inl rfl))

theorem isolated (sx : c.Side u x) (p : Pure M k c.F x i) :
    Isolated M k i (flow u) x := by
  cases u
  · exact c.low x i sx p
  · exact c.high x i sx p

theorem neighbour (u : Bool) (x : X) {a : ℕ} (ra : Red a) :
    ∃ y, c.Side u y ∧ M.L x y = a := by
  obtain ⟨y,e,s⟩ := extreme M ra (show (if u then 3 else 4) = 3 ∨
    (if u then 3 else 4) = 4 by cases u <;> simp) x c.G
  exact ⟨y,s,e⟩

def Stable := ∀ u i j, c.profile u i j → ∀ F : Finset X,
  ∃ d : Cut M k, F ⊆ d.F ∧ d.profile u i j

theorem stableExists [Nonempty X] (proper : ProperThree M k) : ∃ c : Cut M k, c.Stable := by
  classical
  let D := Bool × Fin 3 × Fin 3
  let occurs (t : D) (F : Finset X) :=
    ∃ c : Cut M k, F ⊆ c.F ∧ c.profile t.1 t.2.1 t.2.2
  have pick (t) : ∃ F, occurs t F → ∀ G, occurs t G := by
    by_cases e : ∀ G, occurs t G
    · exact ⟨∅,fun _ ↦ e⟩
    push Not at e
    obtain ⟨F,h⟩ := e
    exact ⟨F,fun o ↦ (h o).elim⟩
  choose bad h using pick
  obtain ⟨d,sub⟩ := cutExists M proper (Finset.univ.biUnion bad)
  exact ⟨d,fun v a b p ↦ h (v,a,b) ⟨d,fun _ e ↦ sub
    (Finset.mem_biUnion.mpr ⟨(v,a,b),Finset.mem_univ _,e⟩),p⟩⟩

def Exits (M : code.Rep X) (k : X → Fin 3) (u : Bool) (i : Fin 3) (x : X) :=
  k x ≠ i ∧ ∃ y, k y = i ∧ M.L x y = flow u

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

variable (proper : ProperThree M k)

include proper in
private theorem returnPoint (p : c.profile u r i) :
    ∃ h w, c.Side (!u) h ∧ k h = i ∧ k w = i ∧
      ∀ y ∈ c.F, M.L y w = flow u ↔ k y = i := by
  obtain ⟨l,lo,_,q⟩ := p
  obtain ⟨h,hi,e⟩ := c.neighbour (!u) l (.inl rfl)
  have red : Red (M.L l h) := .inl e
  have ch := (c.pureLink lo hi q).mp red
  obtain ⟨w,hw,wl⟩ := middle M (blue u) (reverseRed M red)
  have cw : k w = i := by
    cases u
    · exact (((c.test l h w ⟨red,hw,wl,lo,hi⟩).resolve_right
        fun b ↦ exclusive M q b.2.1).1).trans ch
    · exact (((c.test h l w ⟨reverseRed M red,flip M (.inr rfl) wl,
        flip M (.inr rfl) hw,hi,lo⟩).resolve_left fun b ↦ exclusive M q b.2.1).1).trans ch
  refine ⟨h,w,hi,ch,cw,fun y fy ↦ ⟨fun yw ↦ ?_,fun eq ↦ ?_⟩⟩
  · apply (q y fy).mp
    by_contra no
    have a := step M (blue u) yw wl no
    have b := (lo y (c.sub fy)).resolve_left no
    cases u <;> simp [flow] at a b <;> omega
  · have a := (hi y (c.sub fy)).resolve_left fun t ↦ proper _ _ t (eq.trans ch.symm)
    exact step M (blue u) (by cases u <;> exact a) hw fun t ↦ proper _ _ t (eq.trans cw.symm)

private theorem blockOfTests {P : X → Prop}
    (all : ∀ F : Finset X, ∃ w, ∀ x ∈ F, P x → Red (M.L x w)) : Block M P := by
  classical
  choose w h using all
  exact limitBlock M (f := atTop) w fun x p ↦
    (eventually_ge_atTop {x}).mono fun _ e ↦ h _ _ (e (Finset.mem_singleton_self _)) p

include proper in
theorem exitBlock (s : c.Stable) (p : c.profile u r i) : Block M (Exits M k u i) := by
  classical
  apply blockOfTests
  intro F
  have pick (x) : ∃ y, Exits M k u i x → k y = i ∧ M.L x y = flow u := by
    by_cases e : Exits M k u i x
    · obtain ⟨y,h⟩ := e.2
      exact ⟨y,fun _ ↦ h⟩
    · exact ⟨x,fun t ↦ (e t).elim⟩
  choose y edge using pick
  obtain ⟨d,sub,f⟩ := s _ _ _ p (F ∪ F.image y)
  obtain ⟨_,w,_,_,_,eq⟩ := d.returnPoint proper f
  refine ⟨w,fun x fx ex ↦ ?_⟩
  obtain ⟨ky,xy⟩ := edge x ex
  have yw := (eq _ (sub (Finset.mem_union_right _ (Finset.mem_image_of_mem y fx)))).mpr ky
  by_contra nr
  exact ex.1 ((eq x (sub (Finset.mem_union_left _ fx))).mp (step M (blue u) xy yw nr))

theorem barrierBlock (s : c.Stable) (p : c.profile u r i) :
    Block M (Barrier M k i (flow u)) := by
  apply blockOfTests
  intro F
  obtain ⟨d,sub,f⟩ := s _ _ _ p F
  obtain ⟨h,hi,ch,_⟩ := d.mixedPoint f
  refine ⟨h,fun x fx b ↦ (hi x (d.sub (sub fx))).resolve_right ?_⟩
  cases u <;> exact b.2 h ch

include proper in
theorem monoBlock (i : Fin 3) : Block M (fun x ↦ k x = i) :=
  fun _ e ↦ ⟨1,.inl rfl,fun _ f r ↦ proper _ _ (.inl r) (e.trans f.symm)⟩

include proper in
theorem barrierExists (s : c.Stable) (p : c.profile u r i) (ji : j ≠ i) :
    ∃ x, k x = j ∧ Barrier M k i (flow u) x := by
  obtain ⟨root,_,_⟩ := c.full i
  have : Nonempty X := ⟨root⟩
  let B := Barrier M k i (flow u)
  let E := Exits M k u i
  have cov (x) : k x = i ∨ B x ∨ E x := by
    by_cases e : k x = i
    · exact .inl e
    exact .inr (or_iff_not_imp_right.mpr fun n ↦ ⟨e,fun y f a ↦ n ⟨e,y,f,a⟩⟩)
  have edge : ∃ x y, E x ∧ E y ∧ Red (M.L x y) := by
    have b := c.barrierBlock s p
    have m := monoBlock proper i
    rcases blue u with e | e
    · exact separator M cov m b fun x y bx hy h ↦ bx.2 y hy (h.trans e.symm)
    · have rev (x) : B x ∨ k x = i ∨ E x := by specialize cov x; tauto
      exact separator M rev b m fun x y hx by' h ↦
        by'.2 x hx ((flip M (.inl rfl) h).trans e.symm)
  obtain ⟨x,y,ex,ey,xy⟩ := edge
  have pick : ∃ z, E z ∧ k z ≠ j := by
    by_cases a : k x = j
    · exact ⟨y,ey,fun b ↦ proper _ _ xy (a.trans b.symm)⟩
    · exact ⟨x,ex,a⟩
  obtain ⟨z,ez,n⟩ := pick
  obtain ⟨a,ra,miss⟩ := c.exitBlock proper s p z ez
  obtain ⟨w,hw,e⟩ := signedContact M proper z n ra
  exact ⟨w,hw,((cov w).resolve_left (hw ▸ ji : k w ≠ i)).resolve_right fun q ↦ miss w q e⟩

include proper in
theorem eitherExit (x : X) (xi : k x ≠ i) (xj : k x ≠ j) (ij : i ≠ j) (u : Bool) :
    Exits M k u i x ∨ Exits M k u j x := by
  obtain ⟨y,xy,ne⟩ := blueOutside M (blue u) (monoBlock proper (k x)) x
  change k y ≠ k x at ne
  by_cases yi : k y = i
  · exact .inl ⟨xi,y,yi,xy⟩
  · exact .inr ⟨xj,y,by omega,xy⟩

include proper in
theorem eitherWay (u : Bool) (xi : k x ≠ i) :
    Exits M k u i x ∨ Exits M k (!u) i x := by
  obtain ⟨j,jx,ji⟩ : ∃ j : Fin 3, j ≠ k x ∧ j ≠ i := by
    exact (show ∀ a b : Fin 3, ∃ j, j ≠ a ∧ j ≠ b by decide) _ _
  obtain ⟨z,hz,xz⟩ := signedContact M proper x jx.symm (.inr rfl)
  have zx : M.L z x = 1 := by rw [M.L_conv sound.lawful x z,xz]; rfl
  obtain ⟨y,hy,zy⟩ := signedContact M proper z (hz ▸ ji : k z ≠ i) (.inl rfl)
  have n := comparable M (.inl rfl) zx zy
  have nz : M.L x y ≠ 0 := fun h ↦ xi ((congrArg k ((M.eq_zero_iff _ _).mp h)).trans hy)
  have lt : M.L x y < 5 := M.lt _ _
  unfold Red at n
  have e : M.L x y = flow u ∨ M.L x y = flow (!u) := by
    cases u <;> simp [flow] <;> omega
  exact e.imp (fun a ↦ ⟨xi,y,hy,a⟩) (fun a ↦ ⟨xi,y,hy,a⟩)

include proper in
/-- No blue path i,j,i when both i and j are targets on this side. -/
theorem noAlternation (bi : Block M (Exits M k u i)) (bj : Block M (Exits M k u j))
    (hx : k x = i) (hy : k y = j) (xy : M.L x y = flow u)
    (ey : Exits M k u i y) : False := by
  have ij : i ≠ j := by have := ey.1; omega
  have ex : Exits M k u j x := ⟨by omega,y,hy,xy⟩
  obtain ⟨a,ra,miss⟩ := bj x ex
  obtain ⟨t,xt,nt,yt⟩ := outsideBlock M bi ey (xy.symm ▸ blue u) ra
  have nx := proper x t (xt.symm ▸ ra)
  have ny := proper y t yt
  exact miss t ((eitherExit proper t (by omega) (by omega) ij u).resolve_left nt) xt

end RACatalog.S0N2.RA79.Cut
