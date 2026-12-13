/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution.Theory.RA79.FiniteRainbow
import Solution.Theory.RA79.Aligned
import Solution.Theory.RA79.Centres

/-! # Limiting rows of three-colour returns off a finite set of 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffFinite

open Filter

variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3}

/-- A normalized limit. The columns give labels to the high, low and middle
vertices of returns coloured 0, 1 and 2, with a red arrow from low to high. -/
structure Rows (M : code.Rep X) (E : Finset X) (k : X → Fin 3) where
  a : X → ℕ
  b : X → ℕ
  c : X → ℕ
  rows : ∀ x, (Red (a x) ∨ a x = 3) ∧ (Red (b x) ∨ b x = 4) ∧ c x ≠ 0 ∧ c x < 5 ∧
    code.cyc (a x) 2 (b x) = true ∧ code.cyc (a x) 3 (c x) = true ∧
    code.cyc (c x) 3 (b x) = true
  colors : ∀ x, x ∉ E → (Red (a x) → k x ≠ 0) ∧ (Red (b x) → k x ≠ 1) ∧
    (Red (c x) → k x ≠ 2)
  edges : ∀ x y, code.cyc (M.L x y) (a y) (a x) = true ∧
    code.cyc (M.L x y) (b y) (b x) = true ∧ code.cyc (M.L x y) (c y) (c x) = true
  middle : ∀ F : Finset X, ∃ w, w ∉ E ∧ k w = 2 ∧ ∀ x ∈ F, M.L x w = c x
  wall : ∀ e, ∃ x y, Red (c x) ∧ Red (c y) ∧ x ≠ e ∧ y ≠ e ∧ Red (M.L x y)
  matching : ∃ t, (t = a ∨ t = b ∨ t = c) ∧
    ∀ F : Finset X, ¬ IndependentOff M F (fun x ↦ Red (t x))

variable [Nonempty X]

/-- The frame fixes the middle column. On a cofinal family realizing this
column, choose limiting high and low columns simultaneously. -/
private theorem fixed (p : OffFinite M E k) (ok : ¬ Nonempty (Rows M E k)) :
    ∃ G : Finset X, E ⊆ G ∧ ∀ l h w, Return M G l h w → M.L l h = 1 →
      k h = 0 → k l = 1 → k w ≠ 2 := by
  classical
  by_contra! no
  choose l h w ret edge kh kl kw using fun F : Finset X ↦
    no (E ∪ F) Finset.subset_union_left
  have spec (F : Finset X) : Return M F (l F) (h F) (w F) :=
    ⟨(ret F).edge,(ret F).up,(ret F).down,
      fun x hx ↦ (ret F).low x (Finset.mem_union_right _ hx),
      fun x hx ↦ (ret F).high x (Finset.mem_union_right _ hx)⟩
  obtain ⟨P,hit⟩ := frameOfReturns M l h w spec
  choose D sub col using hit
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have mem (x : X) : ∀ᶠ F in f, x ∈ F :=
    ((eventually_ge_atTop {x}).filter_mono (Ultrafilter.of_le _)).mono
      fun _ ge ↦ ge (Finset.mem_singleton_self x)
  have pick (t : Finset X → X) (x : X) :
      ∃ i : Fin 5, ∀ᶠ F in f, M.L x (t (D F)) = i.val :=
    Ultrafilter.eventually_exists_iff.mp
      (Eventually.of_forall fun F ↦ ⟨⟨_,M.lt _ _⟩,rfl⟩)
  choose a ha using pick h
  choose b hb using pick l
  have ev (x : X) : ∀ᶠ F in f, x ∈ D F ∧ M.L x (h (D F)) = (a x).val ∧
      M.L x (l (D F)) = (b x).val ∧ M.L x (w (D F)) = P.f x := by
    filter_upwards [mem x,ha x,hb x] with F fx u v
    exact ⟨sub F fx,u,v,col F x fx⟩
  refine ok ⟨fun z ↦ (a z).val,fun z ↦ (b z).val,P.f,?_,?_,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨F,hz,u,v,t⟩ := (ev z).exists
    rw [← u,← v,← t]
    have q := spec (D F)
    have hl : M.L (h (D F)) (l (D F)) = 2 := by
      rw [M.L_conv sound.lawful,edge]; rfl
    refine ⟨q.high z hz,q.low z hz,mt (M.eq_zero_iff _ _).mp (fun e ↦
      (return_ne (Finset.Subset.rfl (s := D F)) q).2.2 (e ▸ hz)),
      M.lt _ _,?_,?_,?_⟩
    · rw [← hl]; exact M.cyc _ _ _
    · rw [← q.up]; exact M.cyc _ _ _
    · rw [← q.down]; exact M.cyc _ _ _
  · intro z oz
    obtain ⟨F,_,u,v,t⟩ := (ev z).exists
    obtain ⟨ol,oh,ow⟩ := return_ne Finset.subset_union_left (ret (D F))
    rw [← u,← v,← t,← kh (D F),← kl (D F),← kw (D F)]
    exact ⟨p oz oh,p oz ol,p oz ow⟩
  · intro z s
    obtain ⟨F,⟨_,zu,zv,zt⟩,_,su,sv,st⟩ := ((ev z).and (ev s)).exists
    rw [← zu,← zv,← zt,← su,← sv,← st]
    exact ⟨M.cyc _ _ _,M.cyc _ _ _,M.cyc _ _ _⟩
  · intro F
    exact ⟨w (D F),(return_ne Finset.subset_union_left (ret (D F))).2.2,kw _,col F⟩
  · intro e
    obtain ⟨x,y,wx,wy,ox,oy,r⟩ := separatorAway M P.forward.cover P.forward.low
      P.forward.high P.forward.cut e
    exact ⟨x,y,P.fw x wx,P.fw y wy,ox,oy,r⟩
  · obtain ⟨A,t,_,n⟩ := matchingClass M P
    have lift (g : X → ℕ) (h : ∀ x, A x → Red (g x)) (F : Finset X) :
        ¬ IndependentOff M F (fun x ↦ Red (g x)) :=
      fun q ↦ n F fun _ _ u v ↦ q (h _ u) (h _ v)
    have side (d) (blue : d = 3 ∨ d = 4) (same : ∀ x, A x → P.f x = d) :
        ∃ g, (g = (fun z ↦ (a z).val) ∨ g = (fun z ↦ (b z).val) ∨ g = P.f) ∧
          ∀ F : Finset X, ¬ IndependentOff M F (fun x ↦ Red (g x)) := by
      rcases blue with rfl|rfl
      · refine ⟨_,.inr (.inl rfl),lift _ (fun x ax ↦ ?_)⟩
        obtain ⟨F,m,_,v,t⟩ := (ev x).exists
        rw [← v]
        exact ((spec _).sides m).1 (t.trans (same x ax))
      · refine ⟨_,.inl rfl,lift _ (fun x ax ↦ ?_)⟩
        obtain ⟨F,m,u,_,t⟩ := (ev x).exists
        rw [← u]
        exact ((spec _).sides m).2 (t.trans (same x ax))
    rcases t with rfl|rfl|rfl
    · exact side _ P.blue P.fl
    · exact side _ (Deletion.br P.blue) P.fh
    exact ⟨_,.inr (.inr rfl),lift _ P.fw⟩

omit [Nonempty X] in
private theorem restrictReturn {F G : Finset X} {l h w : X} (sub : F ⊆ G)
    (r : Return M G l h w) : Return M F l h w :=
  ⟨r.edge,r.up,r.down,fun x hx ↦ r.low x (sub hx),fun x hx ↦ r.high x (sub hx)⟩

private theorem directed (p : OffFinite M E k)
    (ok : ∀ f, OffFinite M E f → ¬ Nonempty (Rows M E f)) :
    ∃ G : Finset X, E ⊆ G ∧ ∀ l h w, Return M G l h w → M.L l h = 1 →
      k w = k h ∨ k w = k l := by
  classical
  have each (i j : Fin 3) : ∃ G : Finset X, ∀ l h w, Return M G l h w → M.L l h = 1 →
      k h = i → k l = j → k w = i ∨ k w = j := by
    by_cases eq : i = j
    · refine ⟨E,fun l h w r _ u v ↦ ?_⟩
      obtain ⟨ol,oh,_⟩ := return_ne Finset.Subset.rfl r
      exact (p ol oh r.edge (v.trans (u.trans eq).symm)).elim
    let π (a : Fin 3) : Fin 3 := if a = i then 0 else if a = j then 1 else 2
    have inj : Function.Injective π := by
      intro a b h
      unfold π at h
      split_ifs at h <;> omega
    have q : OffFinite M E (π ∘ k) := fun _ _ x y r u ↦ p x y r (inj u)
    obtain ⟨G,_,test⟩ := fixed q (ok _ q)
    refine ⟨G,fun l h w r lh u v ↦ ?_⟩
    by_contra! no
    exact test l h w r lh (by simp [π,u]) (by simp [π,v,Ne.symm eq]) (by simp [π,no.1,no.2])
  choose G test using each
  refine ⟨E ∪ (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion (G i)),
    Finset.subset_union_left,fun l h w r lh ↦ ?_⟩
  refine test (k h) (k l) l h w (restrictReturn ?_ r) lh rfl rfl
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k h,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨k l,Finset.mem_univ _,hx⟩⟩)

/-- Reversing blue interchanges the high and low roles, so the same
directed test disposes of the other orientation of the red edge. -/
private theorem twoColours (p : OffFinite M E k)
    (ok : ∀ (N : code.Rep X) (f : X → Fin 3), OffFinite N E f → ¬ Nonempty (Rows N E f)) :
    Two M E k := by
  classical
  obtain ⟨A,ae,a⟩ := directed p (ok M)
  have q : OffFinite (BlueDual.dual M) E k :=
    fun _ _ x y r ↦ p x y ((BlueDual.red _).mp r)
  obtain ⟨B,_,b⟩ := directed q (ok _)
  refine ⟨A ∪ B,ae.trans Finset.subset_union_left,fun l h w r ↦ ?_⟩
  rcases r.edge with lh | lh
  · exact a l h w (restrictReturn Finset.subset_union_left r) lh
  have s := restrictReturn (Finset.subset_union_right (s₁ := A) (s₂ := B)) r
  have hl : (BlueDual.dual M).L h l = 1 := by
    change BlueDual.swap (M.L h l) = 1
    rw [M.L_conv sound.lawful l h,lh]; rfl
  refine (b h l w ⟨.inl hl,?_,?_,?_,?_⟩ hl).symm
  · change BlueDual.swap (M.L l w) = 3
    rw [flip M (.inl rfl) s.down]; rfl
  · change BlueDual.swap (M.L w h) = 3
    rw [flip M (.inl rfl) s.up]; rfl
  · intro x hx
    exact (s.high x hx).imp (BlueDual.red _).mpr (congrArg BlueDual.swap)
  · intro x hx
    exact (s.low x hx).imp (BlueDual.red _).mpr (congrArg BlueDual.swap)

/-- A finite deletion leaving a three-colouring forces a normalized row system,
possibly after reversing the blue order and permuting colours. -/
theorem rowsExist (p : OffFinite M E k) :
    ∃ (N : code.Rep X) (f : X → Fin 3), OffFinite N E f ∧ Nonempty (Rows N E f) := by
  by_contra! no
  exact p.notTwo (p.twoColours fun N f q ⟨r⟩ ↦ (no N f q).false r)

variable [DecidableEq X] {e f : X}

/-- An ordinary directed edge sought by the two-exception calculation. -/
def Rows.PairCandidate (r : Rows M {e,f} k) (x y : X) :=
  x ∉ ({e,f} : Finset X) ∧ y ∉ ({e,f} : Finset X) ∧ M.L x y = 1 ∧
    ((Red (r.c x) ∧ Red (r.c y)) ∨ (Red (r.c e) ∧ Red (r.c f) ∧
      ((Red (r.a x) ∧ Red (r.a y)) ∨ (Red (r.b x) ∧ Red (r.b y)))))

omit [Nonempty X] in
/-- If both exceptions lie in the middle wall, use the matching in one
of the three columns. Otherwise use the one-point separator theorem. -/
theorem Rows.pairTarget (r : Rows M {e,f} k) : ∃ x y, r.PairCandidate x y := by
  have orient {x y : X} (ox : x ∉ ({e,f} : Finset X)) (oy : y ∉ ({e,f} : Finset X))
      (edge : Red (M.L x y)) (hit : (Red (r.c x) ∧ Red (r.c y)) ∨
        (Red (r.c e) ∧ Red (r.c f) ∧
        ((Red (r.a x) ∧ Red (r.a y)) ∨ (Red (r.b x) ∧ Red (r.b y))))) :
      ∃ u v, r.PairCandidate u v := by
    rcases edge with h|h
    · exact ⟨x,y,ox,oy,h,hit⟩
    exact ⟨y,x,oy,ox,by rw [M.L_conv sound.lawful x y,h]; rfl,by tauto⟩
  by_cases we : Red (r.c e)
  · by_cases wf : Red (r.c f)
    · obtain ⟨t,d,n⟩ := r.matching
      by_contra no
      apply n {e,f}
      intro x y hx hy ox oy edge
      apply no
      apply orient ox oy edge
      rcases d with rfl|rfl|rfl
      · exact .inr ⟨we,wf,.inl ⟨hx,hy⟩⟩
      · exact .inr ⟨we,wf,.inr ⟨hx,hy⟩⟩
      · exact .inl ⟨hx,hy⟩
    obtain ⟨x,y,hx,hy,xe,ye,edge⟩ := r.wall e
    have xf : x ≠ f := fun h ↦ wf (h ▸ hx)
    have yf : y ≠ f := fun h ↦ wf (h ▸ hy)
    exact orient (by simp [xe,xf]) (by simp [ye,yf]) edge (.inl ⟨hx,hy⟩)
  obtain ⟨x,y,hx,hy,xf,yf,edge⟩ := r.wall f
  have xe : x ≠ e := fun h ↦ we (h ▸ hx)
  have ye : y ≠ e := fun h ↦ we (h ▸ hy)
  exact orient (by simp [xe,xf]) (by simp [ye,yf]) edge (.inl ⟨hx,hy⟩)

omit [Nonempty X] in
/-- It suffices to verify elimination of the candidate edges, with the two
exceptional vertices fixed and no prescribed ordering of their labels. -/
theorem noPairOfCheck (ne : e ≠ f)
    (check : ∀ (N : code.Rep X) (g : X → Fin 3), e ≠ f → OffFinite N {e,f} g →
      ∀ (r : Rows N {e,f} g) (x y : X), ¬ r.PairCandidate x y) :
    ¬ OffFinite M {e,f} k := by
  have : Nonempty X := ⟨e⟩
  intro p
  obtain ⟨N,g,q,⟨r⟩⟩ := p.rowsExist
  obtain ⟨x,y,h⟩ := r.pairTarget
  exact check N g ne q r x y h

end RACatalog.S0N2.RA79.OffFinite
