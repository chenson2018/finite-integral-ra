/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution.Theory.RA79.OffColours
import Solution.Theory.RA79.Aligned
import Solution.Theory.RA79.Centres

/-! # Limiting rows of three-colour returns off one vertex of 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffPoint

open Filter

variable {X : Type*} {M : code.Rep X} {e : X} {k : X → Fin 3}

/-- An ordinary point has a blue contact in each other ordinary colour. -/
theorem blueContact (p : OffPoint M e k) {x : X} {i : Fin 3} (o : x ≠ e) (_n : k x ≠ i) :
    ∃ y, y ≠ e ∧ k y = i ∧ ¬ Red (M.L x y) := by
  obtain ⟨j,jx,ji⟩ := (show ∀ a b : Fin 3, ∃ j, j ≠ a ∧ j ≠ b by decide) (k x) i
  obtain ⟨z,oz,hz,xz⟩ := p.signed o jx.symm (.inr rfl)
  have zx : M.L z x = 1 := by rw [M.L_conv sound.lawful x z,xz]; rfl
  obtain ⟨y,oy,hy,zy⟩ := p.signed oz (hz ▸ ji : k z ≠ i) (.inl rfl)
  exact ⟨y,oy,hy,comparable M (.inl rfl) zx zy⟩

/-- The finite elimination statement. Coordinates are outgoing labels to
the high, low and middle points, whose colours are respectively 0, 1 and 2. -/
def RowCheck (M : code.Rep X) (e : X) (k : X → Fin 3) :=
  ∀ (a b c : X → ℕ),
    (∀ x, (Red (a x) ∨ a x = 3) ∧ (Red (b x) ∨ b x = 4) ∧ c x ≠ 0 ∧ c x < 5 ∧
      code.cyc (a x) 2 (b x) = true ∧ code.cyc (a x) 3 (c x) = true ∧
      code.cyc (c x) 3 (b x) = true) →
    (∀ x, x ≠ e → (Red (a x) → k x ≠ 0) ∧ (Red (b x) → k x ≠ 1) ∧
      (Red (c x) → k x ≠ 2)) →
    (∀ x y, code.cyc (M.L x y) (a y) (a x) = true ∧
      code.cyc (M.L x y) (b y) (b x) = true ∧ code.cyc (M.L x y) (c y) (c x) = true) →
    Independent M (fun x ↦ x ≠ e ∧ Red (c x))

/-- The frame fixes the middle column. On a cofinal family realizing this
column, choose limiting high and low columns simultaneously. -/
private theorem fixed (p : OffPoint M e k) (ok : RowCheck M e k) :
    ∃ G : Finset X, e ∈ G ∧ ∀ l h w, Return M G l h w → M.L l h = 1 →
      k h = 0 → k l = 1 → k w ≠ 2 := by
  classical
  have : Nonempty X := ⟨e⟩
  by_contra! no
  choose l h w ret edge kh kl kw using fun F : Finset X ↦
    no (insert e F) (Finset.mem_insert_self _ _)
  have spec (F : Finset X) : Return M F (l F) (h F) (w F) :=
    ⟨(ret F).edge,(ret F).up,(ret F).down,
      fun x hx ↦ (ret F).low x (Finset.mem_insert_of_mem hx),
      fun x hx ↦ (ret F).high x (Finset.mem_insert_of_mem hx)⟩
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
  obtain ⟨x,y,wx,wy,ox,oy,r⟩ := separatorAway M P.forward.cover P.forward.low
    P.forward.high P.forward.cut e
  refine ok (fun z ↦ (a z).val) (fun z ↦ (b z).val) P.f ?_ ?_ ?_
    x y ⟨ox,P.fw x wx⟩ ⟨oy,P.fw y wy⟩ r
  · intro z
    obtain ⟨F,hz,u,v,t⟩ := (ev z).exists
    rw [← u,← v,← t]
    have q := spec (D F)
    have hl : M.L (h (D F)) (l (D F)) = 2 := by
      rw [M.L_conv sound.lawful,edge]; rfl
    refine ⟨q.high z hz,q.low z hz,mt (M.eq_zero_iff _ _).mp (return_ne hz q).2.2.symm,
      M.lt _ _,?_,?_,?_⟩
    · rw [← hl]; exact M.cyc _ _ _
    · rw [← q.up]; exact M.cyc _ _ _
    · rw [← q.down]; exact M.cyc _ _ _
  · intro z oz
    obtain ⟨F,_,u,v,t⟩ := (ev z).exists
    obtain ⟨ol,oh,ow⟩ := return_ne (Finset.mem_insert_self _ _) (ret (D F))
    rw [← u,← v,← t,← kh (D F),← kl (D F),← kw (D F)]
    exact ⟨p oz oh,p oz ol,p oz ow⟩
  · intro z s
    obtain ⟨F,⟨_,zu,zv,zt⟩,_,su,sv,st⟩ := ((ev z).and (ev s)).exists
    rw [← zu,← zv,← zt,← su,← sv,← st]
    exact ⟨M.cyc _ _ _,M.cyc _ _ _,M.cyc _ _ _⟩

private theorem restrictReturn {F G : Finset X} {l h w : X} (sub : F ⊆ G)
    (r : Return M G l h w) : Return M F l h w :=
  ⟨r.edge,r.up,r.down,fun x hx ↦ r.low x (sub hx),fun x hx ↦ r.high x (sub hx)⟩

private theorem directed (p : OffPoint M e k)
    (ok : ∀ f, OffPoint M e f → RowCheck M e f) :
    ∃ G : Finset X, e ∈ G ∧ ∀ l h w, Return M G l h w → M.L l h = 1 →
      k w = k h ∨ k w = k l := by
  classical
  have each (i j : Fin 3) : ∃ G : Finset X, ∀ l h w, Return M G l h w → M.L l h = 1 →
      k h = i → k l = j → k w = i ∨ k w = j := by
    by_cases eq : i = j
    · refine ⟨{e},fun l h w r _ u v ↦ ?_⟩
      obtain ⟨ol,oh,_⟩ := return_ne (Finset.mem_singleton_self _) r
      exact (p ol oh r.edge (v.trans (u.trans eq).symm)).elim
    let π (a : Fin 3) : Fin 3 := if a = i then 0 else if a = j then 1 else 2
    have inj : Function.Injective π := by
      intro a b h
      unfold π at h
      split_ifs at h <;> omega
    have q : OffPoint M e (π ∘ k) := fun _ _ x y r u ↦ p x y r (inj u)
    obtain ⟨G,_,test⟩ := fixed q (ok _ q)
    refine ⟨G,fun l h w r lh u v ↦ ?_⟩
    by_contra! no
    exact test l h w r lh (by simp [π,u]) (by simp [π,v,Ne.symm eq]) (by simp [π,no.1,no.2])
  choose G test using each
  refine ⟨insert e (Finset.univ.biUnion fun i ↦ Finset.univ.biUnion (G i)),
    Finset.mem_insert_self _ _,fun l h w r lh ↦ ?_⟩
  refine test (k h) (k l) l h w (restrictReturn ?_ r) lh rfl rfl
  intro x hx
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k h,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨k l,Finset.mem_univ _,hx⟩⟩)

/-- Reversing blue interchanges the high and low roles, so the same
directed test disposes of the other orientation of the red edge. -/
theorem twoColours (p : OffPoint M e k)
    (ok : ∀ (N : code.Rep X) (f : X → Fin 3), OffPoint N e f → RowCheck N e f) :
    Two M e k := by
  classical
  obtain ⟨A,ae,a⟩ := directed p (ok M)
  have q : OffPoint (BlueDual.dual M) e k :=
    fun _ _ x y r ↦ p x y ((BlueDual.red _).mp r)
  obtain ⟨B,_,b⟩ := directed q (ok _)
  refine ⟨A ∪ B,Finset.mem_union_left _ ae,fun l h w r ↦ ?_⟩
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

end RACatalog.S0N2.RA79.OffPoint
