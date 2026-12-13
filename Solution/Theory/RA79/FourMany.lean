/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ManyVariable
public import Solution.Theory.RA79.OrderedSamples

/-! # Simultaneous roots with a separate varying index -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter
universe u
variable {I X : Type u} {M : code.Rep X}

private theorem liftTest (V : Ultrafilter I) (P : ℕ → Prop) (s t : I → X)
    (h : ∀ᶠ i in V, P (M.L (s i) (t i))) :
    P ((Extension.rep M V).L (Germ.ofFun s) (Germ.ofFun t)) := by
  obtain ⟨_,r,e⟩ := (h.and (Extension.labels M V s t)).exists
  exact (congrArg P e).mp r

private theorem liftNe (V : Ultrafilter I) {s t : I → X}
    (h : ∀ᶠ i in V, s i ≠ t i) :
    (Germ.ofFun s : Germ (V : Filter I) X) ≠ Germ.ofFun t := by
  intro e
  obtain ⟨_,n,r⟩ := (h.and (Germ.coe_eq.mp e)).exists
  exact n r

private theorem injectOfLt {n : ℕ} {f : Fin n → X}
    (h : ∀ i j, i < j → f i ≠ f j) : Function.Injective f := by
  intro i j e
  exact le_antisymm (le_of_not_gt fun g ↦ h j i g e.symm) (le_of_not_gt fun g ↦ h i j g e)

-- The suffix gives the positions of the split block and the root block
-- in the three-block order. The remaining block is a shared parameter.
theorem fourMany01 (nr : ¬ ManyRootExtension M) (V : Ultrafilter I)
    (s t z : I → I → X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ l in V, Red (M.L (s i l) (t j l)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ l in V, ¬ Red (M.L (s j l) (t i l)))
    (c : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (z k l) (s i l)))
    (d : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (z k l) (t i l)))
    (ne : ∀ᶠ k in V, ∀ᶠ k' in V, ∀ᶠ l in V, z k l ≠ z k' l) : False :=
  manyBack (extendNoMany nr V) V (fun i ↦ Germ.ofFun (s i)) (fun i ↦ Germ.ofFun (t i))
    (fun k ↦ Germ.ofFun (z k))
    (c.mono fun i h ↦ h.exists.choose_spec.mono fun k p ↦
      reverseRed _ (liftTest V Red (z k) (s i) p))
    (d.mono fun i h ↦ h.exists.choose_spec.mono fun k p ↦
      reverseRed _ (liftTest V Red (z k) (t i) p))
    (a.mono fun i h ↦ h.mono fun j p ↦ liftTest V Red (s i) (t j) p.exists.choose_spec)
    (b.mono fun i h ↦ h.mono fun j p r ↦
      liftTest V (fun l ↦ ¬ Red l) (s j) (t i) p.exists.choose_spec (reverseRed _ r))
    (ne.mono fun _ h ↦ h.mono fun _ ↦ liftNe V)

theorem fourMany10 (nr : ¬ ManyRootExtension M) (V : Ultrafilter I)
    (s t z : I → I → X)
    (a : ∀ᶠ _ in (V : Filter I), ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (s j l) (t k l)))
    (b : ∀ᶠ _ in (V : Filter I), ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, ¬ Red (M.L (s k l) (t j l)))
    (c : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ l in V, Red (M.L (z i l) (s j l)))
    (d : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ l in V, Red (M.L (z i l) (t j l)))
    (ne : ∀ᶠ i in V, ∀ᶠ i' in V, ∀ᶠ l in V, z i l ≠ z i' l) : False :=
  manyFront (extendNoMany nr V) V (fun j ↦ Germ.ofFun (s j)) (fun j ↦ Germ.ofFun (t j))
    (fun i ↦ Germ.ofFun (z i))
    (c.mono fun i h ↦ h.mono fun j p ↦ liftTest V Red (z i) (s j) p.exists.choose_spec)
    (d.mono fun i h ↦ h.mono fun j p ↦ liftTest V Red (z i) (t j) p.exists.choose_spec)
    (a.exists.choose_spec.mono fun j h ↦ h.mono fun k ↦ liftTest V Red (s j) (t k))
    (b.exists.choose_spec.mono fun j h ↦ h.mono fun k p r ↦
      liftTest V (fun l ↦ ¬ Red l) (s k) (t j) p (reverseRed _ r))
    (ne.mono fun _ h ↦ h.mono fun _ ↦ liftNe V)

theorem fourMany12 (nr : ¬ ManyRootExtension M) (V : Ultrafilter I)
    (s t z : I → I → X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I), Red (M.L (s i j) (t i k)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I), ¬ Red (M.L (s i k) (t i j)))
    (c : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ l in V, Red (M.L (z i l) (s i j)))
    (d : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ l in V, Red (M.L (z i l) (t i j)))
    (ne : ∀ᶠ i in V, ∀ᶠ l in V, ∀ᶠ l' in V, z i l ≠ z i l') : False := by
  obtain ⟨i,p,q,r,u,v⟩ := (a.and (b.and (c.and (d.and ne)))).exists
  exact manyBack nr V (s i) (t i) (z i)
    (r.mono fun _ h ↦ h.exists.choose_spec.mono fun _ ↦ reverseRed M)
    (u.mono fun _ h ↦ h.exists.choose_spec.mono fun _ ↦ reverseRed M)
    (p.mono fun _ h ↦ h.mono fun _ g ↦ g.exists.choose_spec)
    (q.mono fun _ h ↦ h.mono fun _ g m ↦ g.exists.choose_spec (reverseRed M m)) v

theorem fourMany21 (nr : ¬ ManyRootExtension M) (V : Ultrafilter I)
    (s t z : I → I → X)
    (a : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (s i k) (t i l)))
    (b : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, ∀ᶠ l in V, ¬ Red (M.L (s i l) (t i k)))
    (c : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I), Red (M.L (z i j) (s i k)))
    (d : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I), Red (M.L (z i j) (t i k)))
    (ne : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ j' in V, z i j ≠ z i j') : False := by
  obtain ⟨i,p,q,r,u,v⟩ := (a.and (b.and (c.and (d.and ne)))).exists
  exact manyFront nr V (s i) (t i) (z i)
    (r.mono fun _ h ↦ h.mono fun _ g ↦ g.exists.choose_spec)
    (u.mono fun _ h ↦ h.mono fun _ g ↦ g.exists.choose_spec)
    p.exists.choose_spec
    (q.exists.choose_spec.mono fun _ h ↦ h.mono fun _ g m ↦ g (reverseRed M m)) v

-- Choose the required roots first, then a common parameter satisfying
-- all the resulting red tests and all pairwise inequalities.
theorem fourMany20 (nr : ¬ ManyRootExtension M) (V : Ultrafilter I)
    (s t z : I → I → X)
    (a : ∀ᶠ _ in (V : Filter I), ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (s j k) (t j l)))
    (b : ∀ᶠ _ in (V : Filter I), ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ l in V, ¬ Red (M.L (s j l) (t j k)))
    (c : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I), Red (M.L (z i j) (s j k)))
    (d : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I), Red (M.L (z i j) (t j k)))
    (ne : ∀ᶠ i in V, ∀ᶠ i' in V, ∀ᶠ j in V, z i j ≠ z i' j) : False := by
  obtain ⟨n,block⟩ := finiteFront nr V
  obtain ⟨f,red,sep⟩ := chooseMany V (c.and d) ne n
  have distinct : ∀ᶠ j in V, ∀ p q, p < q → z (f p) j ≠ z (f q) j := by
    refine eventually_all.mpr fun p ↦ eventually_all.mpr fun q ↦ ?_
    by_cases h : p < q
    · exact (sep p q h).mono fun _ r _ ↦ r
    exact Eventually.of_forall fun _ r ↦ (h r).elim
  have hits := eventually_all.mpr fun p ↦ (red p).1.and (red p).2
  obtain ⟨j,u,v,m,r⟩ := (a.exists.choose_spec.and
    (b.exists.choose_spec.and (distinct.and hits))).exists
  exact block (s j) (t j) (fun p ↦ z (f p) j) (injectOfLt m)
    (fun p ↦ (r p).1.mono fun _ h ↦ h.exists.choose_spec)
    (fun p ↦ (r p).2.mono fun _ h ↦ h.exists.choose_spec)
    u (v.mono fun _ h ↦ h.mono fun _ g e ↦ g (reverseRed M e))

-- At the last index, preserve all the earlier red tests by sampling
-- against a finite set of points. Each sample gives n distinct roots.
private theorem sampleRoots (M : code.Rep X) (V : Ultrafilter I) (z : I → X)
    (ne : ∀ᶠ l in V, ∀ᶠ l' in V, z l ≠ z l') (n : ℕ) :
    ∃ w : Fin n → Germ (U X : Filter (Finset X)) X, Function.Injective w ∧
      ∀ p x, (∀ᶠ l in V, Red (M.L (z l) x)) →
        Red ((Extension.rep M (U X)).L (w p) (Germ.const x)) := by
  have tests (F : Finset X) : ∀ᶠ l in V, ∀ x ∈ F,
      (∀ᶠ l' in V, Red (M.L (z l') x)) → Red (M.L (z l) x) := by
    refine (eventually_all_finset F).mpr fun x _ ↦ ?_
    by_cases h : ∀ᶠ l in V, Red (M.L (z l) x)
    · exact h.mono fun _ r _ ↦ r
    exact Eventually.of_forall fun _ r ↦ (h r).elim
  choose f keep sep using fun F ↦ chooseMany V (tests F) ne n
  refine ⟨fun p ↦ Germ.ofFun (fun F ↦ z (f F p)),injectOfLt fun i j h ↦ ?_,?_⟩
  · exact liftNe (U X) (Eventually.of_forall fun F ↦ sep F i j h)
  intro p x r
  exact liftTest (U X) Red (fun F ↦ z (f F p)) (fun _ ↦ x)
    ((large {x}).mono fun F m ↦ keep F p x (m (Finset.mem_singleton_self _)) r)

theorem fourMany02 (nr : ¬ ManyRootExtension M) (V : Ultrafilter I)
    (s t z : I → I → X)
    (a : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I), Red (M.L (s i k) (t j k)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ∀ᶠ k in V, ∀ᶠ _ in (V : Filter I), ¬ Red (M.L (s j k) (t i k)))
    (c : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (z k l) (s i k)))
    (d : ∀ᶠ i in V, ∀ᶠ _ in (V : Filter I), ∀ᶠ k in V, ∀ᶠ l in V, Red (M.L (z k l) (t i k)))
    (ne : ∀ᶠ k in V, ∀ᶠ l in V, ∀ᶠ l' in V, z k l ≠ z k l') : False := by
  let R := Extension.rep M (U X)
  let e : X → Germ (U X : Filter (Finset X)) X := Germ.const
  have old (x y) : R.L (e x) (e y) = M.L x y := Extension.preserves M (U X) x y
  obtain ⟨n,block⟩ := finiteFront (extendNoMany (extendNoMany nr (U X)) V) V
  obtain ⟨k₀,_⟩ := ne.exists
  have samples (k : I) : ∃ w : Fin n → Germ (U X : Filter (Finset X)) X,
      (∀ᶠ l in V, ∀ᶠ l' in V, z k l ≠ z k l') →
      Function.Injective w ∧ ∀ p x, (∀ᶠ l in V, Red (M.L (z k l) x)) → Red (R.L (w p) (e x)) := by
    by_cases h : ∀ᶠ l in V, ∀ᶠ l' in V, z k l ≠ z k l'
    · obtain ⟨w,tst⟩ := sampleRoots M V (z k) h n
      exact ⟨w,fun _ ↦ tst⟩
    exact ⟨fun _ ↦ e (z k₀ k₀),fun g ↦ (h g).elim⟩
  choose w good using samples
  refine block (fun i ↦ Germ.ofFun (e ∘ s i)) (fun i ↦ Germ.ofFun (e ∘ t i))
    (fun p ↦ Germ.ofFun (fun k ↦ w k p)) ?_ ?_ ?_ ?_ ?_
  · exact injectOfLt fun i j h ↦ liftNe V
      (ne.mono fun k r ↦ (good k r).1.ne h.ne)
  · exact fun p ↦ c.mono fun i h ↦ liftTest V Red (fun k ↦ w k p) (e ∘ s i)
      ((ne.and h.exists.choose_spec).mono fun k r ↦ (good k r.1).2 p _ r.2)
  · exact fun p ↦ d.mono fun i h ↦ liftTest V Red (fun k ↦ w k p) (e ∘ t i)
      ((ne.and h.exists.choose_spec).mono fun k r ↦ (good k r.1).2 p _ r.2)
  · exact a.mono fun i h ↦ h.mono fun j g ↦ liftTest V Red (e ∘ s i) (e ∘ t j)
      (g.mono fun k r ↦ (congrArg Red (old _ _)).mpr r.exists.choose_spec)
  exact b.mono fun i h ↦ h.mono fun j g ↦ liftTest V (fun l ↦ ¬ Red l) (e ∘ t i) (e ∘ s j)
    (g.mono fun k r p ↦ r.exists.choose_spec (reverseRed M ((congrArg Red (old _ _)).mp p)))

end RACatalog.S0N2.RA79.PageCover.Probe
