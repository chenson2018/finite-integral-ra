/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BipartiteEnd

/-!
# A bipartite high region eventually becomes complete bipartite

First upgrade the ordered comparison of two probes to a single finite
test that works for every probe at once. The key is that a missed
opposite-colour support must also miss all earlier members of the same
colour class. A blue pair across the two classes would now need a
common red source. A high red successor of that source contradicts the
uniform comparison whichever of the two colours it has.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn.BipartiteEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {b : ℕ} {c : X → Bool}
    {F : Finset X} {Q : Probe M} {d e : Bool} {x y : X}

def ProperOn (M : code.Rep X) (b : ℕ) (c : X → Bool) (F : Finset X) :=
  ∀ x y, Extreme M F b x → Extreme M F b y → Red (M.L x y) → c x ≠ c y

/-- Membership in the opposite-colour supports is monotone along
the blue order in either colour class. -/
theorem upward (k : Blue b) (t : ProperOn M b c F)
    (hy : Extreme M F b y) (q : Far Q b) (v : Colour c Q e) (ne : c y ≠ e)
    (xy : M.L x y = b) (hx : Q.support x) : Q.support y := by
  by_contra no
  have imp {a : ℕ} (r : Red a) (s : CoversTail Q y a b) : False := by
    obtain ⟨P,p,py⟩ := UnsignedEnd.extremeProbe (M := M) k r y
    obtain ⟨l,u⟩ := chooseColour c P
    have le := apart ⟨F,t⟩ p q u v ((coversTail_iff k r).mp s P p py)
    obtain ⟨i,hi,ci,z⟩ := ((p F).and (u.and (read P y))).exists
    have bad := t _ _ hy hi (show Red (M.L y (P.val i)) by rw [z,py]; exact r)
    rw [ci] at bad
    revert bad ne
    cases e <;> cases l <;> cases c y <;> simp_all
  exact (tailAbove k q hx xy no).elim (imp (.inl rfl)) (imp (.inr rfl))

private theorem uniformAt (k : Blue b) (t : ProperOn M b c F) (ne : d ≠ e) :
    ∃ E : Finset X, ∀ x, Extreme M E b x → c x = d →
      ∀ Q : Probe M, Far Q b → Colour c Q e → Q.support x := by
  classical
  by_contra! bad
  have one (E : Finset X) : ∃ z, Extreme M E b z ∧ c z = e ∧
      ∀ x ∈ E, Extreme M F b x → c x = d → ¬ Red (M.L x z) := by
    obtain ⟨y,hy,cy,Q,q,v,miss⟩ := bad (F ∪ E)
    have f : Extreme M F b y := fun z m ↦ hy z (Finset.mem_union_left E m)
    obtain ⟨i,hz,cz,agree⟩ := ((q E).and (v.and ((eventually_all_finset E).mpr
      (fun x _ ↦ tests Q x)))).exists
    refine ⟨_,hz,cz,fun x m hx cx r ↦ miss ?_⟩
    have xy := (hy x (Finset.mem_union_right F m)).resolve_left
      (fun a ↦ t _ _ hx f a (cx.trans cy.symm))
    exact upward k t f q v (cy.symm ▸ ne) xy ((agree x m).mpr r)
  choose z hi cz skip using one
  let K : Probe M := ⟨z⟩
  have far : Far K b := fun E ↦ (large E).mono fun i s x m ↦ hi i x (s m)
  have colK : Colour c K e := Eventually.of_forall cz
  have : Nonempty X := ⟨z ∅⟩
  obtain ⟨G,fg,red⟩ := UnsignedEnd.incoming k far
  obtain ⟨l,u⟩ := chooseColour c G
  have le := apart ⟨F,t⟩ fg far u colK red
  have ld : l = d := by cases l <;> cases d <;> cases e <;> simp_all
  obtain ⟨i,fi,ci,h⟩ := ((fg F).and (u.and ((tests K).hit.mp red))).exists
  obtain ⟨j,s,a⟩ := ((large {G.val i}).and h).exists
  exact skip j _ (s (Finset.mem_singleton_self _)) fi (ci.trans ld) a


/-- One test works simultaneously even if the number of distinct
supports is infinite. -/
theorem uniformRegion (k : Blue b) (t : Proper M b c) :
    ∃ E : Finset X, ProperOn M b c E ∧ ∀ x, Extreme M E b x →
      ∀ Q : Probe M, Far Q b → ∀ e, Colour c Q e → (Q.support x ↔ c x ≠ e) := by
  classical
  obtain ⟨F,f⟩ := t
  obtain ⟨G,g⟩ := uniformAt k f (show true ≠ false by decide)
  obtain ⟨H,h⟩ := uniformAt k f (show false ≠ true by decide)
  let E := F ∪ (G ∪ H)
  have sub {z} (hz : Extreme M E b z) : Extreme M F b z :=
    fun y m ↦ hz y (Finset.mem_union_left _ m)
  refine ⟨E,fun _ _ a b ↦ f _ _ (sub a) (sub b),?_⟩
  intro x hx Q q e v
  constructor
  · intro hit
    obtain ⟨i,a,b,r⟩ := ((q F).and (v.and hit)).exists
    exact b ▸ f _ _ (sub hx) a r
  intro ne
  cases u : c x <;> cases e
  · exact False.elim (ne u)
  · exact h x (fun y m ↦ hx y (Finset.mem_union_right F (Finset.mem_union_right G m))) u Q q v
  · exact g x (fun y m ↦ hx y (Finset.mem_union_right F (Finset.mem_union_left H m))) u Q q v
  exact False.elim (ne u)

/-- The ordinary graph, without taking limits, is complete bipartite
after enlarging the finite test. -/
theorem completeRegion (k : Blue b) (t : Proper M b c) :
    ∃ E : Finset X, ∀ x y, Extreme M E b x → Extreme M E b y →
      (Red (M.L x y) ↔ c x ≠ c y) := by
  obtain ⟨E,f,u⟩ := uniformRegion k t
  refine ⟨E,fun x y hx hy ↦ ⟨f _ _ hx hy,fun ne ↦ ?_⟩⟩
  by_contra miss
  obtain ⟨z,xz,yz⟩ := both (.inr rfl) (.inr rfl) (fun eq ↦ ne (congrArg c eq)) miss
  obtain ⟨Q,q,r⟩ := UnsignedEnd.extremeProbe (M := M) k (.inl rfl) z
  obtain ⟨e,v⟩ := chooseColour c Q
  have agrees {w} (hw : Extreme M E b w) (wz : M.L w z = 2) : c w = e := by
    by_contra neq
    obtain ⟨i,h,a⟩ := (((u w hw Q q e v).mpr neq).and (read Q z)).exists
    exact comparable M (.inl rfl) (rev (.inr rfl) wz) (a.trans r) h
  exact ne ((agrees hx xz).trans (agrees hy yz).symm)

end RACatalog.S0N2.RA79.EndColumn.BipartiteEnd
