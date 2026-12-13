/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.FiniteCuts
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Blue contacts with target colours outside a finite set in 79₈₃ -/

@[expose] public section

namespace RACatalog.S0N2.RA79.OffFinite

open Cslib.RelationAlgebra Filter

variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3} {u : Bool} {i j r : Fin 3}
  {x y : X} (c : Cut M E k)

abbrev flow (u : Bool) : ℕ := if u then 4 else 3

theorem blue (u : Bool) : flow u = 3 ∨ flow u = 4 := by cases u <;> simp [flow]

theorem back (e : M.L x y = flow u) : M.L y x = flow (!u) := by
  rw [flip M (blue u) e]
  cases u <;> rfl

def Exits (M : code.Rep X) (E : Finset X) (k : X → Fin 3) (u : Bool) (i : Fin 3) (x : X) :=
  k x ≠ i ∧ x ∉ E ∧ ∃ y, y ∉ E ∧ k y = i ∧ M.L x y = flow u

variable (proper : OffFinite M E k)

namespace Cut

theorem orderSide (sx : c.Side u x) (sy : c.Side (!u) y) :
    Red (M.L x y) ∨ M.L x y = flow u := by
  cases u
  · exact c.order x y sx sy
  · exact (c.order y x sy sx).imp (reverseRed M) (flip M (.inl rfl))

theorem isolated (sx : c.Side u x) (p : Pure M k c.F x i) :
    Isolated M E k i (flow u) x := by
  cases u
  · exact c.low x i sx p
  · exact c.high x i sx p

theorem neighbour (u : Bool) (x : X) {a : ℕ} (ra : Red a) :
    ∃ y, c.Side u y ∧ M.L x y = a := by
  obtain ⟨y,e,s⟩ := extreme M ra (show (if u then 3 else 4) = 3 ∨
    (if u then 3 else 4) = 4 by cases u <;> simp) x c.G
  exact ⟨y,s,e⟩

def Stable := ∀ u i j, c.profile u i j → ∀ F : Finset X,
  ∃ d : Cut M E k, (∀ ⦃x⦄, x ∈ F → x ∉ E → x ∈ d.F) ∧ d.profile u i j

theorem stableExists (proper : OffFinite M E k) (cuts : Cuts M E k) :
    ∃ c : Cut M E k, c.Stable := by
  classical
  let D := Bool × Fin 3 × Fin 3
  let occurs (t : D) (F : Finset X) :=
    ∃ c : Cut M E k, (∀ ⦃x⦄, x ∈ F → x ∉ E → x ∈ c.F) ∧ c.profile t.1 t.2.1 t.2.2
  have pick (t) : ∃ F, occurs t F → ∀ G, occurs t G := by
    by_cases e : ∀ G, occurs t G
    · exact ⟨∅,fun _ ↦ e⟩
    push Not at e
    obtain ⟨F,h⟩ := e
    exact ⟨F,fun o ↦ (h o).elim⟩
  choose bad h using pick
  obtain ⟨d,sub,_⟩ := cutExists proper cuts (Finset.univ.biUnion bad)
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
theorem returnPoint {l : X} (lo : c.Side u l) (q : Pure M k c.F l i) :
    ∃ w, M.L w l = flow u ∧
      ∀ y ∈ c.F, M.L y w = flow u ↔ k y = i := by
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
  have ow : w ∉ E := by
    cases u
    · exact (return_ne c.mem (show Return M c.G l h w from ⟨red,hw,wl,lo,hi⟩)).2.2
    · exact (return_ne c.mem (show Return M c.G h l w from
        ⟨reverseRed M red,flip M (.inr rfl) wl,flip M (.inr rfl) hw,hi,lo⟩)).2.2
  refine ⟨w,wl,fun y fy ↦ ⟨fun yw ↦ ?_,fun eq ↦ ?_⟩⟩
  · apply (q y fy).mp
    by_contra no
    have a := step M (blue u) yw wl no
    have b := (lo y (c.sub fy)).resolve_left no
    cases u <;> simp [flow] at a b <;> omega
  · have a := (hi y (c.sub fy)).resolve_left fun t ↦
      proper (c.ordinary fy) (c.side_ne hi) t (eq.trans ch.symm)
    exact step M (blue u) (by cases u <;> exact a) hw fun t ↦
      proper (c.ordinary fy) ow t (eq.trans cw.symm)

theorem blockOfTests {P : X → Prop}
    (all : ∀ F : Finset X, ∃ w, ∀ x ∈ F, P x → Red (M.L x w)) : Block M P := by
  classical
  choose w h using all
  exact limitBlock M (f := atTop) w fun x p ↦
    (eventually_ge_atTop {x}).mono fun _ e ↦ h _ _ (e (Finset.mem_singleton_self _)) p

include proper in
private theorem exitTest (s : c.Stable) (p : c.profile u r i) (F : Finset X) :
    ∃ (d : Cut M E k) (l w : X), d.Side u l ∧ k l = r ∧ Pure M k d.F l i ∧ M.L w l = flow u ∧
      (∀ x ∈ F, x ∉ E → k x = i → M.L x w = flow u) ∧
      ∀ x ∈ F, Exits M E k u i x → Red (M.L x w) := by
  classical
  have pick (x) : ∃ y, Exits M E k u i x → y ∉ E ∧ k y = i ∧ M.L x y = flow u := by
    by_cases e : Exits M E k u i x
    · obtain ⟨y,h⟩ := e.2.2
      exact ⟨y,fun _ ↦ h⟩
    · exact ⟨x,fun t ↦ (e t).elim⟩
  choose y edge using pick
  obtain ⟨d,sub,f⟩ := s _ _ _ p (F ∪ F.image y)
  obtain ⟨l,sl,kl,q⟩ := f
  obtain ⟨w,wl,eq⟩ := d.returnPoint proper sl q
  refine ⟨d,l,w,sl,kl,q,wl,fun x fx ox ↦ (eq _ (sub (Finset.mem_union_left _ fx) ox)).mpr,
    fun x fx ex ↦ ?_⟩
  obtain ⟨oy,ky,xy⟩ := edge x ex
  have yw := (eq _ (sub (Finset.mem_union_right _ (Finset.mem_image_of_mem y fx)) oy)).mpr ky
  by_contra nr
  exact ex.1 ((eq x (sub (Finset.mem_union_left _ fx) ex.2.1)).mp (step M (blue u) xy yw nr))

include proper in
theorem exitBlock (s : c.Stable) (p : c.profile u r i) : Block M (Exits M E k u i) := by
  apply blockOfTests
  intro F
  obtain ⟨_,_,w,_,_,_,_,_,h⟩ := c.exitTest proper s p F
  exact ⟨w,h⟩

theorem barrierBlock (s : c.Stable) (p : c.profile u r i) :
    Block M (Barrier M E k i (flow u)) := by
  apply blockOfTests
  intro F
  obtain ⟨d,sub,f⟩ := s _ _ _ p F
  obtain ⟨h,hi,ch,_⟩ := d.mixedPoint f
  refine ⟨h,fun x fx b ↦ (hi x (d.sub (sub fx b.2.1))).resolve_right ?_⟩
  cases u <;> exact b.2.2 h (d.side_ne hi) ch

theorem mixedExit (p : c.profile u r j) (sx : c.Side u x)
    (mx : Mixed M k c.F x) (n : k x ≠ j) : Exits M E k u j x := by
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

end Cut
end RACatalog.S0N2.RA79.OffFinite
