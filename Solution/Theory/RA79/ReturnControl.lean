/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FixedWord
public import Solution.Theory.RA79.ManyAnchors

/-!
# Return paths from a probe with an ordinary anchor

If the support misses points arbitrarily far out in the opposite
signed neighbourhood of the anchor, all red neighbours of the anchor
following late samples are themselves high. In particular every return
over finitely many fixed endpoints has a middle blue to the anchor.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal IndependentCut
variable {X : Type*} {M : code.Rep X} {a b : ℕ} {p : X} {H : Probe M}

/-- A whole final segment in one signed red neighbourhood lies in the support. -/
def CoversTail (H : Probe M) (p : X) (a b : ℕ) :=
  ∃ t, M.L p t = a ∧ ∀ x, M.L p x = a → M.L t x = b → H.support x

/-- The sign on the neighbourhood is opposite to the one at the sample. -/
abbrev OppositeTail (H : Probe M) (p : X) (a b : ℕ) :=
  CoversTail H p (3 - a) b

/-- The final segment condition has an equivalent form expressed only
in terms of ordered comparisons between probes at this end. -/
theorem coversTail_iff (k : Blue b) (r : Red a) :
    CoversTail H p a b ↔
      ∀ K : Probe M, Far K b → col K p = a → Red (K.L H) := by
  constructor
  · rintro ⟨t,pt,tail⟩ K f g
    apply (tests H).hit.mpr
    apply ((read K p).and (f {t})).mono
    rintro i ⟨pi,hi⟩
    exact tail _ (pi.trans g) ((hi t (by simp)).resolve_left (comparable M r pt (pi.trans g)))
  intro all
  by_contra no
  unfold CoversTail at no
  push Not at no
  have one (F : Finset X) : ∃ x, M.L p x = a ∧ Extreme M F b x ∧ ¬ H.support x := by
    obtain ⟨t,pt,hi⟩ := signedThreshold (M := M) k p r F
    obtain ⟨x,px,tx,miss⟩ := no t pt
    exact ⟨x,px,hi x px tx,miss⟩
  choose s ps hi miss using one
  let K : Probe M := ⟨s⟩
  have f : Far K b := fun F ↦ (large F).mono fun j sub x m ↦ hi j x (sub m)
  obtain ⟨i,t⟩ := (read K p).exists
  obtain ⟨j,h⟩ := ((tests H).hit.mp (all K f (t.symm.trans (ps i)))).exists
  exact miss j h

/-- A uniform bound on all later neighbours of the anchor, even
when their choice depends on the high sample. -/
def ReturnControl (H : Probe M) (p : X) (b : ℕ) :=
  ∀ F : Finset X, ∀ᶠ j in U X, ∀ w, M.L (H.val j) w = b →
    Red (M.L p w) → Extreme M F b w

theorem controlOfMissing (k : Blue b) (r : Red a) (f : Far H b)
    (e : col H p = a) (no : ¬ OppositeTail H p a b) : ReturnControl H p b := by
  classical
  intro F
  obtain ⟨s,ps,above⟩ := signedThreshold (M := M) k p r F
  obtain ⟨u,pu,after⟩ := signedThreshold (M := M) k p (rr r) F
  unfold OppositeTail CoversTail at no
  push Not at no
  obtain ⟨t,pt,ut,miss⟩ := no u pu
  apply ((read H p).and ((neg miss).and (f {s,t}))).mono
  rintro i ⟨pi,nt,hi⟩ w iw red
  by_cases pw : M.L p w = a
  · have si := (hi s (by simp)).resolve_left (comparable M r ps (pi.trans e))
    exact above w pw (step M k si iw (comparable M r ps pw))
  have eq : M.L p w = 3 - a := by unfold Red at r red; omega
  have ti := (hi t (by simp)).resolve_left nt
  have tw := step M k ti iw (comparable M (rr r) pt eq)
  exact after w eq (step M k ut tw (comparable M (rr r) pu eq))

theorem ReturnControl.fixed (h : ReturnControl H p b) (k : Blue b) (F : Finset X) :
    ∀ᶠ i in U X, ∀ w, M.L (H.val i) w = b → ∀ z ∈ F, M.L w z = b → ¬ Red (M.L p w) := by
  apply (h F).mono
  intro i c w iw z m wz pw
  have t := c w iw pw z m
  rw [flip M k wz] at t
  unfold Red at t
  unfold Blue at k
  omega

/-- A single finite low test works for every low endpoint and middle. -/
theorem ReturnControl.mixed (h : ReturnControl H p b) (k : Blue b) :
    ∃ F : Finset X, ∀ᶠ i in U X, ∀ w l, M.L (H.val i) w = b → M.L w l = b →
      Extreme M F (7 - b) l → ¬ Red (M.L p w) := by
  have : Nonempty X := ⟨p⟩
  obtain ⟨F,test⟩ := uncovered M
  refine ⟨F,(h F).mono fun i c w l iw wl lo pw ↦ ?_⟩
  obtain ⟨z,m,nw,nl⟩ := test w l
  have zw := (c w iw pw z m).resolve_left nw
  have lz := (flip M (br k) ((lo z m).resolve_left nl)).trans (bd k)
  exact tri k zw wl lz

variable {K : Probe M}

/-- Cyclicity determines the sign at every contact in the opposite neighbourhood. -/
theorem oppositeSign (r : Red a) (e : col H p = a) {t : X}
    (pt : M.L p t = 3 - a) (hit : H.support t) : col H t = 3 - a := by
  obtain ⟨i,u,v,w⟩ := ((read H p).and ((read H t).and hit)).exists
  exact v.symm.trans (cyc (rr r) pt (by rw [u,e]; exact r) w).2

/-- Any probe approaching the same end in the opposite neighbourhood
has a prescribed red label when sampled first. -/
theorem OppositeTail.ordered (h : OppositeTail H p a b) (r : Red a)
    (e : col H p = a) (f : Far K b) (g : col K p = 3 - a) : K.L H = 3 - a := by
  obtain ⟨t,pt,tail⟩ := h
  obtain ⟨i,lab,pi,hi⟩ := ((labels K H).and ((read K p).and (f {t}))).exists
  have tx := (hi t (by simp)).resolve_left (comparable M (rr r) pt (pi.trans g))
  obtain ⟨_,u,v⟩ := (lab.and (read H (K.val i))).exists
  exact u.symm.trans (v.trans (oppositeSign r e (pi.trans g) (tail _ (pi.trans g) tx)))

/-- Two tails supply a single interval of simultaneous ordinary anchors. -/
theorem OppositeTail.common (h : OppositeTail H p a b) (g : OppositeTail K p a b)
    (k : Blue b) (r : Red a) (e : col H p = a) (d : col K p = a) :
    ∃ t, M.L p t = 3 - a ∧ ∀ x, M.L p x = 3 - a → M.L t x = b →
      col H x = 3 - a ∧ col K x = 3 - a := by
  classical
  obtain ⟨u,pu,hu⟩ := h
  obtain ⟨v,pv,hv⟩ := g
  obtain ⟨t,pt,hi⟩ := extreme M (rr r) k p {u,v}
  have ut := (hi u (by simp)).resolve_left (comparable M (rr r) pu pt)
  have vt := (hi v (by simp)).resolve_left (comparable M (rr r) pv pt)
  refine ⟨t,pt,fun x px tx ↦ ⟨oppositeSign r e px (hu x px ?_),
    oppositeSign r d px (hv x px ?_)⟩⟩
  · exact step M k ut tx (comparable M (rr r) pu px)
  exact step M k vt tx (comparable M (rr r) pv px)


/-- One finite low test also ensures that when l and p have the same
sign towards h, the middle lies strictly below p. -/
theorem ReturnControl.below (h : ReturnControl H p b) (k : Blue b)
    (r : Red a) (e : col H p = a) :
    ∃ F : Finset X, ∀ᶠ i in U X, ∀ w l, M.L (H.val i) w = b → M.L w l = b →
      Extreme M F (7 - b) l → M.L l (H.val i) = a → M.L w p = b := by
  classical
  obtain ⟨F,ok⟩ := h.mixed k
  refine ⟨insert p F, ((read H p).and ok).mono ?_⟩
  rintro i ⟨ph,c⟩ w l hw wl lo lh
  have nw := c w l hw wl (fun x m ↦ lo x (Finset.mem_insert_of_mem m))
  have np := sameRed M (show Red (M.L p (H.val i)) by rw [ph,e]; exact r)
    ((ph.trans e).trans lh.symm)
  have pl := (lo p (Finset.mem_insert_self _ _)).resolve_left np
  exact step M k wl ((flip M (br k) pl).trans (bd k)) (fun t ↦ nw (reverseRed M t))

/-- Every tested member of the support needs a return. All the
middles of each of these returns are blue to the anchor. -/
def ControlledAt (H : Probe M) (p : X) (b : ℕ) (F : Finset X) (x : X) :=
  ∀ z ∈ F, H.support z →
    (∃ w, M.L x w = b ∧ M.L w z = b) ∧
    ∀ w, M.L x w = b → M.L w z = b → Blue (M.L p w)

theorem ReturnControl.required (h : ReturnControl H p b) (k : Blue b)
    (r : Red a) (e : col H p = a) (F : Finset X) :
    ∀ᶠ i in U X, ControlledAt H p b F (H.val i) := by
  have all : ∀ᶠ i in U X, ∀ z ∈ F, H.support z ↔ Red (M.L z (H.val i)) :=
    (eventually_all_finset _).mpr fun z _ ↦ tests H z
  apply ((h.fixed k F).and ((read H p).and all)).mono
  rintro i ⟨ok,px,hits⟩ z m red
  refine ⟨middle M k (reverseRed M ((hits z m).mp red)),fun w xw wz ↦ ?_⟩
  have nr := ok w xw z m wz
  have nz : M.L p w ≠ 0 := by
    intro zero
    have pw := (M.eq_zero_iff p w).mp zero
    subst w
    exact rb r (br k) ((px.trans e).symm.trans (flip M k xw))
  have lt : M.L p w < 5 := M.lt p w
  unfold Red at nr
  unfold Blue
  omega

open scoped Classical in
/-- The endpoint requests may depend on the set of earlier points,
for example by using chosen witnesses on pairs of earlier terms. -/
theorem controlledWord (k : Blue b) (r : Red a) (J : Bool → Probe M)
    (f : ∀ c, Far (J c) b) (e : ∀ c, col (J c) p = a)
    (word : ℕ → Bool) (T : ℕ → Finset X → Finset X) :
    ∃ w : ℕ → X, (∀ n, M.L p (w n) = a ∧
      let H := J (word n)
      let F := T n (Finset.univ.image fun i : Fin n ↦ w i.val)
      (∀ z ∈ F, M.L z (w n) = col H z) ∧
      (ReturnControl H p b → ControlledAt H p b F (w n))) ∧
      ∀ i j, i < j → M.L (w i) (w j) = b := by
  apply UnsignedEnd.chainOfProbes r (fun n ↦ J (word n)) (fun n ↦ f _) (fun n ↦ e _)
    (fun n F x ↦ (∀ z ∈ T n F, M.L z x = col (J (word n)) z) ∧
      (ReturnControl (J (word n)) p b → ControlledAt (J (word n)) p b (T n F) x))
  intro n F
  apply Eventually.and ((eventually_all_finset _).mpr fun z _ ↦ read (J (word n)) z)
  by_cases h : ReturnControl (J (word n)) p b
  · exact (h.required k r (e _) (T n F)).mono fun _ ok _ ↦ ok
  exact Eventually.of_forall fun _ hc ↦ (h hc).elim

/-- For two prescribed probes either a whole interval of opposite anchors
works simultaneously, or at least one letter obeys return control. -/
theorem returnAlternative (k : Blue b) (r : Red a) (J : Bool → Probe M)
    (f : ∀ c, Far (J c) b) (e : ∀ c, col (J c) p = a) :
    (∃ t, M.L p t = 3 - a ∧ ∀ x, M.L p x = 3 - a → M.L t x = b →
      ∀ c, col (J c) x = 3 - a) ∨ ∃ c, ReturnControl (J c) p b := by
  by_cases h : ∀ c, OppositeTail (J c) p a b
  · obtain ⟨t,pt,both⟩ := (h false).common (h true) k r (e false) (e true)
    refine .inl ⟨t,pt,fun x px tx c ↦ ?_⟩
    cases c
    · exact (both x px tx).1
    exact (both x px tx).2
  push Not at h
  obtain ⟨c,hc⟩ := h
  exact .inr ⟨c,controlOfMissing k r (f c) (e c) hc⟩

end RACatalog.S0N2.RA79.EndColumn

namespace RACatalog.S0N2.RA79
open Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn
variable {X : Type*} {M : code.Rep X} {b : ℕ}

/-- Choose representatives of the two letters before requesting any word,
so that the same alternative holds for every word and all tests. -/
theorem FixedAnchor.returnAlternative (h : FixedAnchor M b) (k : Blue b) :
    ∃ (p z : X) (a d : ℕ) (J : Bool → Probe M), Red a ∧ Red d ∧
      (∀ c, Far (J c) b) ∧ (∀ c, col (J c) p = a) ∧
      (∀ c, col (J c) z = if c then d else b) ∧
      ((∃ t, M.L p t = 3 - a ∧ ∀ x, M.L p x = 3 - a → M.L t x = b →
        ∀ c, col (J c) x = 3 - a) ∨ ∃ c, ReturnControl (J c) p b) := by
  obtain ⟨p,z,a,d,r,s,u,v⟩ := (fixedAnchor_iff_recurs k).mp h
  obtain ⟨H,fh,ph,zh⟩ := u.probe k r
  obtain ⟨K,fk,pk,zk⟩ := v.probe k r
  let J (c : Bool) := if c then H else K
  have f : ∀ c, Far (J c) b := by
    rintro (_|_)
    · exact fk
    exact fh
  have e : ∀ c, col (J c) p = a := by
    rintro (_|_)
    · exact pk
    exact ph
  refine ⟨p,z,a,d,J,r,s,f,e,?_,EndColumn.returnAlternative k r J f e⟩
  rintro (_|_)
  · exact zk
  exact zh

end RACatalog.S0N2.RA79
