/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnControl

/-!
# How one blue comparison forces red entries in an entire column

Suppose p is in the high support H, p < u and u is outside H.
A return from h to p forces a whole signed tail at u into H.
In particular, if the ordered entry G,H is blue and the support of
H is not contained in that of G, one entire red sign in the row
of G leads to probes K whose ordered entry K,H is red.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {G H K : Probe M} {p u : X} {b a : ℕ}

private theorem prevent (k : Blue b) (f : Far H b) (r : Red a)
    (pu : M.L p u = b) (no : ¬ CoversTail H u a b) :
    ∀ᶠ i in U X, ∀ w, M.L (H.val i) w = b → M.L w p = b → M.L u w ≠ a := by
  have ne : u ≠ p := by
    rintro rfl
    rw [M.L_self] at pu
    unfold Blue at k
    omega
  obtain ⟨t,ut,pt⟩ := bracket M r k ne
  unfold CoversTail at no
  push Not at no
  obtain ⟨x,ux,tx,miss⟩ := no t ut
  apply ((f {x}).and (neg miss)).mono
  rintro i ⟨hi,nx⟩ w hw wp uw
  have xh := (hi x (Finset.mem_singleton_self _)).resolve_left nx
  have xw := step M k xh hw (comparable M r ux uw)
  exact tri k pt (step M k tx xw (comparable M r ut uw)) wp

/-- The sign depends on u and H. Every point sufficiently late in
that one signed neighbourhood lies in the support. -/
theorem tailAbove (k : Blue b) (f : Far H b) (hit : H.support p)
    (pu : M.L p u = b) (miss : ¬ H.support u) :
    CoversTail H u 1 b ∨ CoversTail H u 2 b := by
  by_contra! bad
  obtain ⟨i,hp,hi,nu,c,d⟩ := (hit.and ((f {u}).and ((neg miss).and
    ((prevent k f (.inl rfl) pu bad.1).and (prevent k f (.inr rfl) pu bad.2))))).exists
  have uh := (hi u (Finset.mem_singleton_self _)).resolve_left nu
  obtain ⟨w,hw,wp⟩ := middle M k (reverseRed M hp)
  exact (diagonal M k uh hw wp pu).elim (c w hw wp) (d w hw wp)

/-- A sign whose entire row of high targets feeds into H in red. -/
def RedTargets (G H : Probe M) (b a : ℕ) : Prop :=
  ∀ K : Probe M, Far K b → G.L K = a → Red (K.L H)

theorem redTargetsOfTails (k : Blue b) (r : Red a)
    (h : ∀ᶠ i in U X, CoversTail H (G.val i) a b) : RedTargets G H b a := by
  intro K f e
  obtain ⟨i,t,lab⟩ := (h.and (labels G K)).exists
  obtain ⟨_,v,w⟩ := ((read K (G.val i)).and lab).exists
  exact (coversTail_iff k r).mp t K f (v.symm.trans (w.trans e))

theorem redTargetsOfDifference (k : Blue b) (f : Far G b) (g : Far H b)
    (gh : G.L H = b) (hit : H.support p) (miss : ¬ G.support p) :
    RedTargets G H b 1 ∨ RedTargets G H b 2 := by
  have tails : ∀ᶠ i in U X, CoversTail H (G.val i) 1 b ∨ CoversTail H (G.val i) 2 b := by
    apply ((f {p}).and ((neg miss).and ((tests H).observes G))).mono
    rintro i ⟨hi,np,t⟩
    exact tailAbove k g hit ((hi p (by simp)).resolve_left np) (fun u ↦ rb (t.mp u) k gh)
  by_cases h : ∀ᶠ i in U X, CoversTail H (G.val i) 1 b
  · exact .inl (redTargetsOfTails k (.inl rfl) h)
  exact .inr (redTargetsOfTails k (.inr rfl)
    ((tails.and (neg h)).mono fun i e ↦ e.1.resolve_left e.2))

end RACatalog.S0N2.RA79.EndColumn
