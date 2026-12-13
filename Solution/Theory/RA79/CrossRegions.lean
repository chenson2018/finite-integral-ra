/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossGraph

/-!
# Passing class restrictions to ordinary regions

If a statement holds for every joint sample of two classes, it holds
throughout their ordinary regions after a finite test. This applies
also to a single class and to pairs at the same end.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b c : ℕ}
  {v : Vertex M b} {w : Vertex M c} {H : Ultrafilter X}

def region (v : Vertex M b) (F : Finset X) :=
  {x | Extreme M F b x ∧ hitsAcross M b x = v.val}

theorem region_mem [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    (h : H ∈ probes v) (F : Finset X) : region v F ∈ H :=
  (h.1 F).and ((generic_neighbours k sep h.1).mono fun _ e ↦ e.trans h.2)

theorem region_unique {v' : Vertex M b} {F G : Finset X} {x : X}
    (h : x ∈ region v F) (g : x ∈ region v' G) : v = v' :=
  Subtype.ext (h.2.symm.trans g.2)

theorem regions_disjoint [Nonempty X] (M : code.Rep X) (_k : Blue b) :
    ∃ F : Finset X, ∀ (v : Vertex M b) (w : Vertex M (7 - b)),
      Disjoint (region v F) (region w F) := by
  obtain ⟨F,t⟩ := uncovered M
  refine ⟨F,fun _ _ ↦ Set.disjoint_left.mpr ?_⟩
  intro x h g
  obtain ⟨p,m,n,_⟩ := t x x
  have e := ((h.1 p m).resolve_left n).symm.trans ((g.1 p m).resolve_left n)
  unfold Blue at _k
  omega

theorem limit_mem [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    (f : Finset X → X) (h : ∀ F, f F ∈ region v F) :
    (Ultrafilter.of (atTop : Filter (Finset X))).map f ∈ probes v := by
  let D := Ultrafilter.of (atTop : Filter (Finset X))
  have a : AtEnd M b (D.map f) := by
    intro F
    have u : ∀ᶠ G in D, F ≤ G := (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    exact u.mono fun G e p m ↦ (h G).1 p (e m)
  obtain ⟨F,e⟩ := (pull (generic_neighbours k sep a)).exists
  exact ⟨a,e.symm.trans (h F).2⟩

theorem uniform_region [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
    {P : X → Prop} (h : ∀ H ∈ probes v, ∀ᶠ x in H, P x) :
    ∃ F, ∀ x ∈ region v F, P x := by
  classical
  by_contra! bad
  choose f g n using bad
  obtain ⟨F,p⟩ := (pull (h _ (limit_mem k sep f g))).exists
  exact n F p

theorem uniform_pair [Nonempty X] (k : Blue b) (l : Blue c)
    (s : JointSeparation M b) (t : JointSeparation M c)
    {P : ℕ → Prop} (h : ∀ H ∈ probes v, ∀ K ∈ probes w, ∀ d, Joint M H K d → P d) :
    ∃ F, ∀ x ∈ region v F, ∀ y ∈ region w F, P (M.L x y) := by
  classical
  by_contra! bad
  choose x a y g n using bad
  let D := Ultrafilter.of (atTop : Filter (Finset X))
  have one : ∀ᶠ F in D, ∃ d : Fin 5, M.L (x F) (y F) = d.val :=
    Eventually.of_forall fun _ ↦ ⟨⟨_,M.lt _ _⟩,rfl⟩
  obtain ⟨d,u⟩ := Ultrafilter.eventually_exists_iff.mp one
  obtain ⟨F,e⟩ := u.exists
  exact n F (e.symm ▸ h _ (limit_mem k s x a) _ (limit_mem l t y g) _ (ofMaps D x y u))

theorem region_cover [Nonempty X] (k : Blue b) (sep : JointSeparation M b) :
    ∀ᶠ F : Finset X in atTop, ∀ x, Extreme M F b x → ∃! v : Vertex M b, x ∈ region v F := by
  classical
  suffices h : ∃ G, ∀ x, Extreme M G b x → ∃ v : Vertex M b, hitsAcross M b x = v.val by
    obtain ⟨G,t⟩ := h
    apply (eventually_ge_atTop G).mono
    intro F s x e
    obtain ⟨v,a⟩ := t x fun p m ↦ e p (s m)
    exact ⟨v,⟨e,a⟩,fun _ g ↦ region_unique g (show x ∈ region v F from ⟨e,a⟩)⟩
  by_contra! bad
  choose f g n using bad
  let D := Ultrafilter.of (atTop : Filter (Finset X))
  have a : AtEnd M b (D.map f) := by
    intro F
    have u : ∀ᶠ G in D, F ≤ G := (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    exact u.mono fun G e p m ↦ g G p (e m)
  obtain ⟨F,e⟩ := (pull (generic_neighbours k sep a)).exists
  exact n F (vertex a) e

/-- One finite test transfers all restrictions on joint labels to
ordinary pairs in their respective classes. -/
theorem region_pairs [Nonempty X] (k : Blue b) (l : Blue c)
    (s : JointSeparation M b) (t : JointSeparation M c) :
    ∀ᶠ F : Finset X in atTop, ∀ (v : Vertex M b) (w : Vertex M c),
      ∀ x ∈ region v F, ∀ y ∈ region w F,
        ∃ H ∈ probes v, ∃ K ∈ probes w, Joint M H K (M.L x y) := by
  have : Finite (Vertex M b) := finite k s
  have : Finite (Vertex M c) := finite l t
  apply eventually_all.mpr
  intro v
  apply eventually_all.mpr
  intro w
  obtain ⟨G,p⟩ := uniform_pair (v := v) (w := w) k l s t
    (P := fun d ↦ ∃ H ∈ probes v, ∃ K ∈ probes w, Joint M H K d)
    fun H h K g _ e ↦ ⟨H,h,K,g,e⟩
  apply (eventually_ge_atTop G).mono
  intro F sub x h y g
  exact p x ⟨fun z m ↦ h.1 z (sub m),h.2⟩ y ⟨fun z m ↦ g.1 z (sub m),g.2⟩

theorem region_edges [Nonempty X] (k : Blue b) (sep : JointSeparation M b) :
    ∀ᶠ F : Finset X in atTop, ∀ (v : Vertex M b) (w : Vertex M (7 - b)),
      ∀ x ∈ region v F, ∀ y ∈ region w F, Red (M.L x y) ↔ adj v w := by
  apply (region_pairs k (br k) sep (sep.flip k)).mono
  intro F p v w x h y g
  obtain ⟨H,a,L,c,j⟩ := p v w x h y g
  rw [adj_iff k a c]
  refine ⟨fun r ↦ ⟨_,r,j⟩,fun e ↦ ?_⟩
  obtain ⟨W,_,u,z⟩ := sep H L a.1 c.1 e
  obtain ⟨A,m,B,n,r⟩ := eventually_prod_iff.mp (redRectangle k a.1 c.1 u z)
  obtain ⟨D,rfl,rfl,q⟩ := j
  obtain ⟨_,eq,f,d⟩ := (q.and ((pull m).and (pull n))).exists
  exact eq ▸ r f d

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
