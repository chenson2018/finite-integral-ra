/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ThreeHits

/-!
# When the red graph in a high region is bipartite

A two-colouring of the red edges above one finite test already makes
the ordered red comparisons complete between the two colours. For every
ordinary point each signed neighbourhood eventually has a single colour.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn.BipartiteEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {b a : ℕ} {P Q : Probe M}
    {c : X → Bool} {x : X}

def Proper (M : code.Rep X) (b : ℕ) (c : X → Bool) : Prop :=
  ∃ F : Finset X, ∀ x y, Extreme M F b x → Extreme M F b y → Red (M.L x y) → c x ≠ c y

def Colour (c : X → Bool) (P : Probe M) (d : Bool) := ∀ᶠ i in U X, c (P.val i) = d

theorem chooseColour (c : X → Bool) (P : Probe M) : ∃ d, Colour c P d :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ ↦ ⟨_,rfl⟩)

variable {d e : Bool}

theorem apart (t : Proper M b c) (p : Far P b) (q : Far Q b)
    (u : Colour c P d) (v : Colour c Q e) (h : Red (P.L Q)) : d ≠ e := by
  obtain ⟨F,f⟩ := t
  obtain ⟨i,hi,ci,l⟩ := ((p F).and (u.and (labels P Q))).exists
  obtain ⟨j,hj,cj,z⟩ := ((q F).and (v.and l)).exists
  rw [← ci,← cj]
  exact f _ _ hi hj (z.symm ▸ h)

private theorem missing (k : Blue b) (t : Proper M b c) (p : Far P b) (q : Far Q b)
    (u : Colour c P d) (v : Colour c Q e) (ne : d ≠ e)
    (hit : Q.support x) (miss : ¬ P.support x) (blue : P.L Q = b) : False := by
  obtain ⟨F,f⟩ := t
  obtain ⟨i,hi,ci,test,m,s⟩ := ((p F).and (u.and ((p {x}).and
    ((neg miss).and ((tests Q).observes P))))).exists
  have imp {a : ℕ} (r : Red a) (tail : CoversTail Q (P.val i) a b) : False := by
    obtain ⟨K,far,red⟩ := UnsignedEnd.extremeProbe (M := M) k r (P.val i)
    obtain ⟨l,w⟩ := chooseColour c K
    have nr := apart ⟨F,f⟩ far q w v ((coversTail_iff k r).mp tail K far red)
    obtain ⟨j,hj,cj,z⟩ := ((far F).and (w.and (read K (P.val i)))).exists
    have bad := f _ _ hi hj (show Red (M.L (P.val i) (K.val j)) by rw [z,red]; exact r)
    rw [ci,cj] at bad
    cases d <;> cases e <;> cases l <;> simp_all
  have pair := tailAbove k q hit ((test x (by simp)).resolve_left m)
    (fun h ↦ rb (s.mp h) k blue)
  exact pair.elim (imp (.inl rfl)) (imp (.inr rfl))

/-- The order of sampling is arbitrary. Both orders give red when the
colours differ, even when the probes were selected independently. -/
theorem complete (k : Blue b) (t : Proper M b c) (p : Far P b) (q : Far Q b)
    (u : Colour c P d) (v : Colour c Q e) : Red (P.L Q) ↔ d ≠ e := by
  refine ⟨apart t p q u v,fun ne ↦ ?_⟩
  have : Nonempty X := ⟨P.val ∅⟩
  obtain ⟨K,h,r⟩ := UnsignedEnd.incoming k q
  obtain ⟨l,w⟩ := chooseColour c K
  have nl := apart t h q w v r
  have eq : l = d := by cases l <;> cases d <;> cases e <;> simp_all
  have z : ¬ Red (K.L P) := fun a ↦ apart t h p w u a eq
  obtain ⟨i,g,m⟩ := (((tests Q).hit.mp r).and ((tests P).observes K)).exists
  exact (values q P).resolve_right (missing k t p q u v ne g (mt m.mp z))


private theorem eventuallyAbove {R : X → Prop}
    (h : ∀ P : Probe M, Far P b → ∀ᶠ i in U X, R (P.val i)) :
    ∃ F : Finset X, ∀ z, Extreme M F b z → R z := by
  by_contra! no
  choose f hi bad using no
  let P : Probe M := ⟨f⟩
  have p : Far P b := fun E ↦ (large E).mono fun i s x m ↦ hi i x (s m)
  obtain ⟨i,r⟩ := (h P p).exists
  exact bad i r

/-- A fixed high support agrees with the opposite colour on some
high region. The finite test may depend on the chosen support. -/
theorem region (k : Blue b) (t : Proper M b c) (q : Far Q b) (v : Colour c Q e) :
    ∃ F : Finset X, ∀ z, Extreme M F b z → (Q.support z ↔ c z ≠ e) := by
  apply eventuallyAbove
  intro P p
  obtain ⟨d,u⟩ := chooseColour c P
  exact (u.and ((tests Q).observes P)).mono fun _ h ↦
    h.2.trans (by rw [h.1,complete k t p q u v])

/-- At every ordinary point each red sign determines a colour of high
neighbours. This does not require that the point itself is high. -/
theorem sameSign (k : Blue b) (t : Proper M b c) (p : Far P b) (q : Far Q b)
    (u : Colour c P d) (v : Colour c Q e) (r : Red a)
    (px : col P x = a) (qx : col Q x = a) : d = e := by
  by_contra ne
  have red := (complete k t p q u v).mpr ne
  have h := (cycle (s := atPoint M x) (t := P) (u := Q)
    (show Red (col P x) by rw [px]; exact r) (show Red (col Q x) by rw [qx]; exact r) red).1
  change col Q x = 3 - col P x at h
  unfold Red at r
  omega

theorem signedRegion (k : Blue b) (t : Proper M b c) (x : X) (r : Red a) :
    ∃ (d : Bool) (F : Finset X), ∀ z, Extreme M F b z → M.L x z = a → c z = d := by
  obtain ⟨Q,q,e⟩ := UnsignedEnd.extremeProbe (M := M) k r x
  obtain ⟨d,v⟩ := chooseColour c Q
  refine ⟨d,eventuallyAbove ?_⟩
  intro P p
  obtain ⟨l,u⟩ := chooseColour c P
  apply (u.and (read P x)).mono
  rintro i ⟨ci,z⟩ eq
  exact ci.trans (sameSign k t p q u v r (z.symm.trans eq) e)

/-- On sufficiently late signed neighbours there is no variation in
membership of any one high support, even at points outside the region. -/
theorem signedTail (k : Blue b) (t : Proper M b c) (q : Far Q b) (x : X) (r : Red a) :
    ∃ y, M.L x y = a ∧ ∀ z, M.L x z = a → M.L y z = b → (Q.support z ↔ Q.support y) := by
  classical
  obtain ⟨e,v⟩ := chooseColour c Q
  obtain ⟨F,f⟩ := region k t q v
  obtain ⟨d,G,g⟩ := signedRegion k t x r
  obtain ⟨s,xs,above⟩ := IndependentCut.signedThreshold (M := M) k x r (F ∪ G)
  obtain ⟨y,xy,high⟩ := extreme M r k x (F ∪ G ∪ {s})
  have sy := (high s (by simp)).resolve_left (comparable M r xs xy)
  have yes (z) (xz : M.L x z = a) (sz : M.L s z = b) : Q.support z ↔ d ≠ e := by
    have hz := above z xz sz
    rw [f z (fun p m ↦ hz p (Finset.mem_union_left G m)),
      g z (fun p m ↦ hz p (Finset.mem_union_right F m)) xz]
  exact ⟨y,xy,fun z xz yz ↦ (yes z xz (step M k sy yz (comparable M r xs xz))).trans
    (yes y xy sy).symm⟩

end RACatalog.S0N2.RA79.EndColumn.BipartiteEnd
