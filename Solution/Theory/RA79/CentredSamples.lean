/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndOpen

/-! # Sampling the centre together with its middle under end agreement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I J A K H B : Vertex M} {b c : ℕ}
  {F G : Finset X} {w : X}

structure Centred (I J A : Vertex M) (b : ℕ) : Prop where
  mid : Mid I J A b
  ret : ∃ d, EndReturn I J A b d

/-- Keep the comparisons to every earlier point that the return
forces, even when no other middle has been specified yet. -/
structure Marker (I J A : Vertex M) (b : ℕ) (F : Finset X) (w : X) : Prop where
  out : w ∉ F
  exactOn : ∀ t ∈ F, A.val t ↔ Red (M.L t w)
  centre : I.val w
  leaf : ¬ J.val w
  self : ¬ A.val w
  up : ∀ t ∈ F, ¬ J.val t → ¬ A.val t → M.L t w = b
  down : ∀ t ∈ F, ¬ I.val t → ¬ A.val t → M.L w t = b

theorem Marker.restrict (h : Marker I J A b G w) (s : F ⊆ G) : Marker I J A b F w :=
  ⟨fun m ↦ h.out (s m),fun x m ↦ h.exactOn x (s m),h.centre,h.leaf,h.self,
    fun x m ↦ h.up x (s m),fun x m ↦ h.down x (s m)⟩

namespace Centred
variable (p : Centred I J A b) (all : EndReflection M)
include p

theorem blue : Blue b := by obtain ⟨_,r⟩ := p.ret; exact r.blue
theorem left : I.EndAt (7 - b) := by obtain ⟨_,r⟩ := p.ret; exact r.leftEnd
theorem right : J.EndAt b := by obtain ⟨_,r⟩ := p.ret; exact r.rightEnd
theorem i : I.IsEnd := p.left.isEnd (br p.blue)
theorem j : J.IsEnd := p.right.isEnd p.blue
theorem edge : I.Adj J := p.mid.left

theorem contact : A.Adj I := by
  intro F
  obtain ⟨x,o,h,e⟩ := p.mid.centre.right F
  exact ⟨x,o,h.1,e⟩

include all in
theorem miss : ¬ A.Adj J := by
  obtain ⟨_,r⟩ := p.ret
  exact fun h ↦ r.two all p.edge ⟨p.contact,h⟩

theorem sampleOfMiss (n : ¬ A.Adj J) (F : Finset X) :
    ∃ l ∉ F, (∀ x ∈ F, (I.val x ↔ Red (M.L x l)) ∧ (Red (M.L x l) ∨ M.L x l = 7 - b)) ∧
      ∃ w, Marker I J A b F w ∧ M.L w l = b := by
  classical
  obtain ⟨_,r⟩ := p.ret
  obtain ⟨E,e⟩ := ((forcesNotOfNotFrom n).both
    (forcesNotOfNotFrom (noSelf A)))
  obtain ⟨l,o,h,_,w,u,_,hw,wl,s,t,f⟩ := r.sample (F ∪ E)
  obtain ⟨a,k⟩ := e w (fun m ↦ u (by simp [m])) (fun x m ↦ f x (by simp [m]))
  have i := (r.cover w).resolve_right (not_or.mpr ⟨a,k⟩)
  refine ⟨l,fun m ↦ o (by simp [m]),fun x m ↦ s x (by simp [m]),w,
    ⟨fun m ↦ u (by simp [m]),fun x m ↦ f x (by simp [m]),i,a,k,?_,?_⟩,wl⟩
  · intro x m j n
    obtain ⟨v,g⟩ := t x (by simp [m])
    exact step M p.blue (g.resolve_left (mt v.mpr j)) hw (mt (f x (by simp [m])).mpr n)
  intro y m j n
  obtain ⟨v,g⟩ := s y (by simp [m])
  have ly := (flip M (br p.blue) (g.resolve_left (mt v.mpr j))).trans (bd p.blue)
  exact step M p.blue wl ly (fun z ↦ n ((f y (by simp [m])).mpr (reverseRed M z)))

include all in
theorem sample (F : Finset X) :
    ∃ l ∉ F, (∀ x ∈ F, (I.val x ↔ Red (M.L x l)) ∧ (Red (M.L x l) ∨ M.L x l = 7 - b)) ∧
      ∃ w, Marker I J A b F w ∧ M.L w l = b :=
  p.sampleOfMiss (p.miss all) F

include all in
theorem marker (F : Finset X) : ∃ w, Marker I J A b F w := by
  obtain ⟨_,_,_,w,h,_⟩ := p.sample all F
  exact ⟨w,h⟩

/-- A finite test on middle samples only. -/
def Test (_ : Centred I J A b) (P : X → Prop) :=
  ∃ F, ∀ w, Marker I J A b F w → P w

omit p in
theorem Test.ofForces {P : X → Prop} (p : Centred I J A b) (f : Forces M A.val P) :
    p.Test P := by
  obtain ⟨F,t⟩ := f
  exact ⟨F,fun w m ↦ t w m.out m.exactOn⟩

omit p in
theorem Test.pair {P Q : X → Prop} {p : Centred I J A b} (u : p.Test P) (v : p.Test Q) :
    p.Test (fun x ↦ P x ∧ Q x) := by
  classical
  obtain ⟨F,f⟩ := u
  obtain ⟨G,g⟩ := v
  exact ⟨F ∪ G,fun w h ↦ ⟨f w (h.restrict Finset.subset_union_left),
    g w (h.restrict Finset.subset_union_right)⟩⟩

theorem avoids (h : ¬ A.Adj H) : p.Test (fun x ↦ ¬ H.val x) :=
  Test.ofForces p (forcesNotOfNotFrom h)

include all in
theorem back {d : ℕ} (k : Blue d) : ReflectsAt M I.val d := by
  intro Q h
  exact p.mid.reflects all p.j p.i k h

include all in
theorem shared (e : H.IsEnd) (h : I.Adj H) : ∃ x, H.val x ∧ A.val x := by
  obtain ⟨x,_,u,_⟩ := ((From.forceEnd (h.endSymm all p.i e) all (br p.blue)).pair
    (From.forceEnd p.contact all (br p.blue))).sample p.left ∅
  exact ⟨x,u⟩

include all in
theorem observes (h : H.IsEnd) (back : ∀ {d}, Blue d → ReflectsAt M H.val d) :
    p.Test (fun w ↦ H.val w ↔ A.Adj H) := by
  obtain ⟨_,k,e⟩ := h
  exact Test.ofForces p (all.testAt k e (back k))

end Centred
end RACatalog.S0N2.RA79.PageCover.Vertex
