/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndWeights

/-!
# The blue cut produced by one incidence between the ends

The side of the cut at an ordinary point remembers the actual
comparison with the return middle. It matters which side is chosen
when the two endpoint supports overlap.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ}
  {i : Index M b} {j : Index M (7 - b)} {x y : X}

structure IncidenceCut (i : Index M b) (j : Index M (7 - b)) where
  W : X → Prop
  lower : X → Prop
  upper : X → Prop
  block : Block M W
  cover : ∀ x, lower x ∨ upper x ∨ W x
  low : ∀ x, lower x → j.val x
  high : ∀ x, upper x → i.val x
  order : ∀ x y, upper x → lower y → M.L x y ≠ b

theorem Hits.separate (k : Blue b) (h : Hits i j) : Nonempty (IncidenceCut i j) := by
  classical
  obtain ⟨A,D,W,_,la,hd,r⟩ := h.ret k
  choose l _ u _ w away _ uw wl ll hh ww using r.sample
  let p : Probe M := ⟨w⟩
  let c := EndColumn.col p
  have facts (x : X) :
      (c x = b ∨ c x = 7 - b ∨ W.val x) ∧ (c x = b → j.val x) ∧
      (c x = 7 - b → i.val x) := by
    obtain ⟨F,v,e⟩ := ((large {x}).and (EndColumn.read p x)).exists
    have m := v (Finset.mem_singleton_self x)
    have eq : M.L x (w F) = c x := e
    rw [← eq,← hd,← la]
    obtain ⟨a,s⟩ := ll F x m
    obtain ⟨d,t⟩ := hh F x m
    rw [a,d,ww F x m]
    refine ⟨?_,?_,?_⟩
    · have n : M.L x (w F) ≠ 0 := fun g ↦ away F ((M.eq_zero_iff _ _).mp g ▸ m)
      have z : M.L x (w F) < 5 := M.lt _ _
      unfold Red
      unfold Blue at k
      omega
    · intro xw
      by_contra e
      exact tri k xw (wl F) ((flip M (br k) (s.resolve_left e)).trans (bd k))
    intro xw
    by_contra e
    exact tri k (t.resolve_left e) (uw F) ((flip M (br k) xw).trans (bd k))
  refine ⟨W.val,(fun x ↦ c x = b),(fun x ↦ c x = 7 - b),W.property.allFrom.block,
    fun x ↦ (facts x).1,fun x ↦ (facts x).2.1,fun x ↦ (facts x).2.2,?_⟩
  intro x y u v xy
  obtain ⟨F,f,g⟩ := ((EndColumn.read p x).and (EndColumn.read p y)).exists
  exact tri k xy (g.trans v) ((flip M (br k) (f.trans u)).trans (bd k))

namespace IncidenceCut

variable (C : IncidenceCut i j)

theorem outside [Nonempty X] (k : Blue b) : ∃ z, C.upper z := by
  obtain ⟨_,test⟩ := blockTest M
  obtain ⟨z,_,a,c⟩ := test _ _ (idxBlock (br k) j) C.block
  exact ⟨z,((C.cover z).resolve_left (mt (C.low z) a)).resolve_right c⟩

/-- If no red neighbour of x meets the low support, x cannot belong
to the middle block. Otherwise a whole signed neighbourhood of x
would be on the upper side of the cut. -/
theorem isolated (k : Blue b) (one : ∀ z, Red (M.L x z) → ¬ j.val z) : ¬ C.W x := by
  classical
  have : Nonempty X := ⟨x⟩
  intro wx
  obtain ⟨d,r,n⟩ := C.block x wx
  obtain ⟨_,test⟩ := blockTest M
  obtain ⟨y,_,t,v⟩ := test _ _ (idxBlock k i) C.block
  have ne : y ≠ x := fun e ↦ v (e.symm ▸ wx)
  have low := ((C.cover y).resolve_right (fun p ↦ p.elim (mt (C.high y) t) v))
  obtain ⟨z,xz,yz⟩ := bracket M r (br k) ne.symm
  have up := ((C.cover z).resolve_left (mt (C.low z) (one z (xz.symm ▸ r)))).resolve_right
    (fun w ↦ n z w xz)
  exact C.order z y up low ((flip M (br k) yz).trans (bd k))

end IncidenceCut
end RACatalog.S0N2.RA79.UnsignedEnd
