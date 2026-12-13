/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleParts
public import Solution.Theory.RA79.SingleSink
public import Solution.Theory.RA79.SingleExtend

/-! # Two independent classes across a signed cut -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop}

private theorem freeByDirection (r : Red d) (no : ∀ u v, A u → A v → M.L u v ≠ d) :
    Independent M A := by
  intro u v hu hv e
  have f := rev e (rfl : M.L u v = M.L u v)
  have := no u v hu hv
  have := no v u hv hu
  unfold Red at e r
  omega

private theorem freeAcross (ha : Independent M A) (hb : Independent M B)
    (cross : ∀ u v, A u → B v → ¬ Red (M.L u v)) :
    Independent M (fun v ↦ A v ∨ B v) := by
  rintro u v (hu|hu) (hv|hv) e
  · exact ha u v hu hv e
  · exact cross u v hu hv e
  · exact cross v u hv hu (reverseRed M e)
  · exact hb u v hu hv e

include k cov cut ind apart disj wy hz lx

/-- A lower point in the remainder touching the distinguished upper class
receives an edge in direction d and is nonrecurrent. -/
theorem moveContact (six : ExactPalette M 6) (r : Red d)
    (a : SignedCover M L H W b (3 - d) A)
    (hp : Rest M L W (7 - b) d p) (hit : MeetsClass M H A p) :
    Outside M L W (7 - b) p ∧ ∃ i, Single M H W b (3 - d) i ∧ M.L i p = d := by
  obtain ⟨i,hi,ni,e⟩ := hit
  have s := a.sign i hi ni
  have ip : M.L i p = d := by
    by_contra n
    have f : M.L i p = 3 - d := by unfold Red at e r; omega
    have g := singleContact k cov cut ind apart disj wy hz lx six (rr r) s hp.1 f
    rw [rd r] at g
    exact hp.2 g
  exact ⟨(singleSink k cov cut ind apart disj wy hz lx r s hp.1 ip).1,i,s,ip⟩

theorem moveFree (six : ExactPalette M 6) (r : Red d)
    (a : SignedCover M L H W b (3 - d) A) :
    Independent M (fun v ↦ (H v ∧ A v ∧ HasNext M H A d v) ∨
      (Rest M L W (7 - b) d v ∧ MeetsClass M H A v ∧ ¬ Both M L W b v)) := by
  have contact := fun {p} ↦ moveContact (p := p) k cov cut ind apart disj wy hz lx six r a
  apply freeAcross
  · apply freeByDirection r
    rintro u v ⟨_,au,_⟩ ⟨_,av,t,_,at',vt⟩ uv
    exact BlockPath a.block r uv vt au av at'
  · apply freeByDirection r
    rintro u v ⟨hu,mu,_⟩ ⟨hv,mv,_⟩
    obtain ⟨_,i,s,iu⟩ := contact hu mu
    exact (singleSink k cov cut ind apart disj wy hz lx r s hu.1 iu).2.2 v (contact hv mv).1
  rintro h p ⟨hh,ah,t,ht,at',ht'⟩ ⟨hp,hit,np⟩ e
  obtain ⟨out,i,s,ip⟩ := contact hp hit
  obtain ⟨block,avoid⟩ := singleExtend k cov cut ind apart disj wy hz lx six (rr r) a
    out np s (ip.trans (rd r).symm)
  have nh : Outside M H W b h := ⟨hh,fun rep ↦ avoid h ⟨hh,rep⟩ e ah⟩
  have ph := (singleSinkContact k cov cut ind apart disj wy hz lx r s hp.1 ip nh
    (reverseRed M e)).1
  exact BlockPath block r ph ht' (.inr rfl) (.inl ⟨hh,ah⟩) (.inl ⟨ht,at'⟩)

omit k cov cut ind apart disj wy hz lx in
theorem stayFree (r : Red d) (a : SignedCover M L H W b (3 - d) A) :
    Independent M (fun v ↦ (H v ∧ ¬ A v) ∨
      (Rest M L W (7 - b) d v ∧ ¬ HasPrev M L W b d v ∧ ¬ MeetsClass M H A v)) := by
  apply freeAcross a.free
  · apply freeByDirection r
    rintro u v ⟨hu,_⟩ ⟨_,nv,_⟩ uv
    exact nv ⟨u,hu,uv⟩
  rintro i p ⟨hi,ni⟩ ⟨_,_,miss⟩ e
  exact miss ⟨i,hi,ni,e⟩

end RACatalog.S0N2.RA79.IndependentCut
