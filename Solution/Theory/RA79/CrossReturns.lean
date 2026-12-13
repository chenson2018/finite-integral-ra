/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossPartners
public import Solution.Theory.RA79.CrossGraph

/-!
# Marks at a mixed return and the case of equal ordered signs

The blue sides need only be available as independent joint comparisons.
This section uses no external tests.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L T W U : Ultrafilter X}

structure BlueSides (M : code.Rep X) (H L W : Ultrafilter X) (b : ℕ) : Prop where
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  hw : Joint M H W b
  wl : Joint M W L b

theorem blueSides (k : Blue b) (h : AtEnd M b H) (l : AtEnd M (7 - b) L)
    (j : JointRed M H L) : ∃ W, BlueSides M H L W b := by
  obtain ⟨d,s,u⟩ := j
  obtain ⟨W,f⟩ := u.path (b := b) (by rcases k with rfl|rfl <;> decide)
    (by rcases s with rfl|rfl <;> rcases k with rfl|rfl <;> decide)
  exact ⟨W,h,l,f.sides.2.1,f.sides.2.2⟩

namespace BlueSides

theorem swap (a : BlueSides M H L W b) (k : Blue b) : BlueSides M L H W (7 - b) := by
  have e : code.conv b = 7 - b := by rcases k with rfl|rfl <;> decide
  exact ⟨a.lo,by rw [bd k]; exact a.hi,e ▸ a.wl.reverse,e ▸ a.hw.reverse⟩

theorem free (a : BlueSides M H L W b) (k : Blue b) : Escapes W :=
  a.wl.escapesLeft k a.lo

theorem below (a : BlueSides M H L W b) (k : Blue b)
    (m : first M T W = b) : Red (first M T L) := by
  apply (a.lo.colour T).resolve_right
  intro f
  have c := a.wl.before T
  rw [m,f] at c
  rcases k with rfl|rfl <;> contradiction

theorem above (a : BlueSides M H L W b) (k : Blue b)
    (m : first M T W = 7 - b) : Red (first M T H) :=
  (a.swap k).below (br k) m

theorem force (a : BlueSides M H L W b) (k : Blue b)
    (p : AtEnd M b U) (r : Red (first M T W)) (e : first M T W = first M T U) :
    first M U W = 7 - b :=
  aboveFirst k (upperBound k a.lo a.wl) p r e

theorem left (a : BlueSides M H L W b) (k : Blue b) (s : Red (first M H L)) :
    first M H W = b ∨ first M H W = 3 - first M H L := by
  rcases mark_cases M H k (a.free k) with r|e|e
  · have ne : first M H W ≠ first M H L := by
      intro f
      exact noSelf M L ((a.swap k).above (br k)
        ((a.swap k).force (br k) a.lo r f))
    unfold Red at r s
    omega
  · exact .inl e
  exact (noSelf M H (a.above k e)).elim

end BlueSides

private theorem redDiff (s : Red d) : d ≠ 3 - d := by rcases s with rfl|rfl <;> decide

/-- Equal ordered red signs forbid an incoming red comparison from a third probe. -/
theorem equal_no_incoming (k : Blue b) (s : Red d) (h : AtEnd M b H)
    (l : AtEnd M (7 - b) L) (f : first M H L = d) (g : first M L H = d)
    (t : AtEnd M b T) (r : Red (first M T H)) (j : JointRed M L T) : False := by
  have hf : Red (first M H L) := f.symm ▸ s
  have lg : Red (first M L H) := g.symm ▸ s
  have sign {a : ℕ} (p : Red a) (e : Joint M L T a) :
      a = 3 - d ∧ first M T H = 3 - d := by
    obtain ⟨u,v⟩ := red_cycle p r lg (e.after H)
    rw [g] at v
    unfold Red at p
    omega
  obtain ⟨a,p,e⟩ := j
  obtain ⟨av,th⟩ := sign p e
  have ht : first M H T = b := (t.colour H).resolve_left fun u ↦ by
    have z := (red_cycle hf p u (e.before H)).1
    exact redDiff s (f.symm.trans (z.trans av))
  have tl : first M T L = 7 - b := (l.colour T).resolve_left fun u ↦ by
    have v := (red_cycle r hf u (triangle M T H L)).1
    exact redDiff s (f.symm.trans (v.symm.trans th))
  have lt : first M L T = 3 - d := by
    rcases t.colour L with v|v
    · exact (sign v (separate M L T)).1
    obtain ⟨W,w⟩ := blueSides k t l (show JointRed M L T from ⟨a,p,e⟩).symm
    have top : first M H W ≠ 7 - b := fun u ↦ rb (w.above k u) k ht
    have lw : Red (first M L W) := by
      rcases mark_cases M L k (w.free k) with x|x|x
      · exact x
      · exact (noSelf M L (w.below k x)).elim
      exact (rb (w.above k x) k v).elim
    have nd : first M L W ≠ d := fun x ↦ top (w.force k h lw (x.trans g.symm))
    have hw : first M H W = b := by
      rcases mark_cases M H k (w.free k) with x|x|x
      · have q := (red_cycle lg x lw (triangle M L H W)).2
        rw [g] at q
        have y := (red_cycle hf lw x (triangle M H L W)).1
        exact (redDiff s (f.symm.trans (y.trans q))).elim
      · exact x
      exact (top x).elim
    obtain ⟨K,V,m⟩ := mixed (M := M) L (br k) lw
    have kw : first M K W = 7 - b :=
      m.below W (by rw [bd k]; exact upperBound k l w.wl) rfl
    have kh := opposite_marks k h kw hw
    have q := (red_cycle lw kh lg (m.hl.after H)).1
    have y := (red_cycle (w.above k kw) r kh (triangle M K T H))
    unfold Red at lw s
    omega
  obtain ⟨U,W,m⟩ := mixed (M := M) T k s
  have w : BlueSides M T U W b := ⟨t,m.lo,m.hw,m.wl⟩
  have lu : ¬ Red (first M L U) := fun u ↦ by
    have q := red_cycle (show Red (first M L T) from lt.symm ▸ rr s) s u (m.hl.before L)
    exact redDiff s (q.1.symm.trans lt)
  have top : first M H W ≠ 7 - b := fun u ↦ rb (w.above k u) k ht
  have tw : first M T W = b := by
    rcases mark_cases M T k (w.free k) with x|x|x
    · have ne : first M T W ≠ d := fun a ↦
        noSelf M U (w.below k (m.below W (m.bounds k t).2 a))
      have n := top ∘ w.force k h x
      apply False.elim
      apply n
      unfold Red at x s
      omega
    · exact x
    exact (noSelf M T (w.above k x)).elim
  have lw : first M L W = 7 - b := by
    rcases mark_cases M L k (w.free k) with x|x|x
    · by_cases z : first M L W = d
      · exact (top (w.force k h x (z.trans g.symm))).elim
      have sub : first M L W = first M L T := by unfold Red at x s; omega
      exact (noSelf M T (w.above k (w.force k t x sub))).elim
    · exact (lu (w.below k x)).elim
    exact x
  have tri := triangle M T L W
  rw [tl,tw,lw] at tri
  rcases k with rfl|rfl <;> contradiction

theorem BlueSides.equalLeft (a : BlueSides M H L W b) (k : Blue b) (s : Red d)
    (f : first M H L = d) (g : first M L H = d) : first M H W = b := by
  rcases a.left k (f.symm ▸ s) with eq|eq
  · exact eq
  rw [f] at eq
  obtain ⟨D,V,m⟩ := mixed (M := M) H k (rr s)
  have dw := m.below W (upperBound (br k) (a.swap k).lo (a.swap k).wl) eq
  exact (equal_no_incoming (br k) s a.lo (a.swap k).lo g f m.lo
    (a.below k dw) ⟨_,rr s,m.hl⟩).elim

/-- Equal ordered red signs force every mixed return to separate the endpoints. -/
theorem BlueSides.equal (a : BlueSides M H L W b) (k : Blue b) (s : Red d)
    (f : first M H L = d) (g : first M L H = d) : Separates M H L W b :=
  ⟨a.hi,a.lo,a.free k,a.equalLeft k s f g,(a.swap k).equalLeft (br k) s g f⟩

/-- If L has an equal-sign partner P, a one-way hit into L fixes
both comparisons between P and the source. -/
theorem equal_target {P : Ultrafilter X} {r : ℕ}
    (k : Blue b) (s : Red d) (o : OneWay M H L b d)
    (p : AtEnd M b P) (v : Red r) (pl : first M P L = r) (lp : first M L P = r) :
    first M P L = 3 - d ∧ first M P H = d ∧ first M H P = b := by
  have j : JointRed M H L := ⟨_,o.forward.symm ▸ s,separate M H L⟩
  have hp : first M H P = b := (p.colour H).resolve_left fun q ↦
    equal_no_incoming k v p o.lo pl lp o.hi q j.symm
  have ph : Red (first M P H) := by
    apply (o.hi.colour P).resolve_right
    intro e
    obtain ⟨W,w⟩ := blueSides k o.hi o.lo j
    have pw : first M P W = b := by
      rcases mark_cases M P k (w.free k) with a|a|a
      · obtain ⟨D,_,m⟩ := mixed (M := M) P k a
        have dw := m.below W (upperBound (br k) (w.swap k).lo (w.swap k).wl) rfl
        exact (equal_no_incoming (br k) v o.lo (by rw [bd k]; exact p)
          lp pl m.lo (w.below k dw) ⟨_,a,m.hl⟩).elim
      · exact a
      exact (rb (w.above k a) k e).elim
    rcases mark_cases M L k (w.free k) with a|a|a
    · obtain ⟨K,_,m⟩ := mixed (M := M) L (br k) a
      have kw := m.below W (by rw [bd k]; exact upperBound k o.lo w.wl) rfl
      have u := m.lo
      rw [bd k] at u
      exact equal_no_incoming k v p o.lo pl lp u (opposite_marks k p kw pw) ⟨_,a,m.hl⟩
    · exact noSelf M L (w.below k a)
    exact rb (w.above k a) k o.backward
  have f := triangle M P H L
  rw [o.forward,pl] at f
  obtain ⟨u,g⟩ := red_cycle ph s v f
  exact ⟨pl.trans (by rwa [u] at g),u,hp⟩

theorem PartnerTests.partnerSign (t : PartnerTests M) {N V P S : Ultrafilter X}
    (k : Blue b) (s : Red d) (p : PartnerInstance M H L N V P S b d) :
    first M P L = 3 - d ∧ first M P H = d ∧ first M H P = b := by
  obtain ⟨r,u⟩ := p.sep.hits k
  by_cases eq : first M L P = first M P L
  · exact equal_target k s p.way p.sep.hi r rfl eq
  have pl : first M P L = 3 - d := by
    by_contra bad
    apply t.partner₀ k s p <;> unfold Red at r s u <;> omega
  have lp : first M L P = d := by unfold Red at r s u; omega
  have ph := (p.way.hi.colour P).resolve_right (t.partner₁ k s p pl lp)
  have f := triangle M P H L
  rw [p.way.forward,pl] at f
  refine ⟨pl,(red_cycle ph s (rr s) f).1,(p.sep.hi.colour H).resolve_left fun z ↦ ?_⟩
  have g := triangle M H P L
  rw [p.way.forward,pl] at g
  exact t.partner₂ k s p pl lp (red_cycle z (rr s) s g).1

theorem PartnerTests.partner (t : PartnerTests M) (sep : ReciprocalSeparation M)
    (k : Blue b) (h : AtEnd M b H) : HasPartner M b H := by
  by_contra u
  obtain ⟨L,l,s⟩ := t.outgoing k h
  have o : OneWay M H L b (first M H L) :=
    ⟨h,l,rfl,(h.colour L).resolve_left fun r ↦ u ⟨L,l,s,r⟩⟩
  obtain ⟨N,V,c⟩ := conditional (M := M) H k (rr s)
  have no := t.missed k s o u c
  obtain ⟨P,p,v,w⟩ := t.path sep k s o u
  rw [bd k] at p
  obtain ⟨T,f⟩ := sep k p l w v
  obtain ⟨a,g,z⟩ := t.partnerSign k s ⟨o,u,t.incident k s o u,c,no,f⟩
  exact t.paired k s o c no f a g z

end RACatalog.S0N2.RA79.PairSamples
