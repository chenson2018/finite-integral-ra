/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageCover
public import Solution.Theory.RA79.Nesting

/-!
# Splitting pages of a finite cover in 79₈₃

For any rich set A, two fixed disjoint edges of the cover work over
every finite sample. The first has an infinite chain of pages red to
the sample of A. Every increasing pair of the chain has a red path of
length two whose middle completes the second edge and is blue to the
sample of A. Each of the two families has constant labels on the sample.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter

variable {X : Type*} {M : code.Rep X} {A : X → Prop} {F G : Finset X}

def Completes (M : code.Rep X) (e : X × X) (z : X) :=
  M.L e.1 e.2 = 1 ∧ M.L e.2 z = 1 ∧ M.L z e.1 = 1

/-- A red neighbourhood realized exactly over every finite sample by
a point outside the sample. -/
def Limit (M : code.Rep X) (A : X → Prop) :=
  ∀ G : Finset X, ∃ z ∉ G, ∀ u ∈ G, A u ↔ Red (M.L u z)

private theorem stabilize (z : Finset X → X) :
    ∃ A : X → Prop, ∀ G : Finset X, ∃ D : Finset X, G ⊆ D ∧
      ∀ u ∈ G, A u ↔ Red (M.L u (z D)) := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let A (u : X) := ∀ᶠ D in f, Red (M.L u (z D))
  refine ⟨A,fun G ↦ ?_⟩
  have large : ∀ᶠ D in f, G ⊆ D :=
    (eventually_ge_atTop G).filter_mono (Ultrafilter.of_le _)
  apply (large.and ((eventually_all_finset G).mpr ?_)).exists
  intro u _
  by_cases h : A u
  · exact (show ∀ᶠ D in f, Red (M.L u (z D)) from h).mono fun _ r ↦ iff_of_true h r
  have m : ∀ᶠ D in f, ¬ Red (M.L u (z D)) :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
  exact m.mono fun _ r ↦ iff_of_false h r

theorem extend (rich : Rich M A) :
    ∃ B : X → Prop, Limit M B ∧ ∀ u, A u → B u := by
  classical
  choose z out hit using rich
  obtain ⟨B,test⟩ := stabilize (M := M) z
  refine ⟨B,fun G ↦ ?_,fun u a ↦ ?_⟩
  · obtain ⟨D,s,e⟩ := test G
    exact ⟨z D,fun m ↦ out D (s m),e⟩
  obtain ⟨D,s,e⟩ := test {u}
  have h := Finset.mem_singleton_self u
  exact (e _ h).mpr (hit D _ (s h) a)

/-- Both families avoid the test. -/
structure Diagram (M : code.Rep X) (A : X → Prop) (G : Finset X)
    (e f : X × X) (x : ℕ → X) (t : ℕ → ℕ → X) : Prop where
  chain : BlueChain M x
  first : ∀ i, Completes M e (x i)
  second : ∀ i j, i < j → Completes M f (t i j)
  path : ∀ i j, i < j → M.L (x i) (t i j) = 1 ∧ M.L (t i j) (x j) = 1
  sample : ∀ u ∈ G, ∀ i j, i < j →
    u ≠ x i ∧ u ≠ t i j ∧ M.L u (x i) = M.L u (x 0) ∧
    M.L u (t i j) = M.L u (t 0 1) ∧
    (A u ↔ Red (M.L u (x i))) ∧
    (Red (M.L u (x i)) → Blue (M.L u (t i j)))

private theorem clear {u x t y : X} (p : M.L x t = 1) (q : M.L t y = 1)
    (same : M.L u x = M.L u y) :
    u ≠ t ∧ (Red (M.L u x) → Blue (M.L u t)) := by
  have ne : u ≠ t := by
    rintro rfl
    rw [rev (.inl rfl) p,q] at same
    contradiction
  refine ⟨ne,fun r ↦ ?_⟩
  have nr : ¬ Red (M.L u t) := by
    rcases r with a|a
    · exact sameRed M (.inl (same.symm.trans a)) (same.symm.trans (a.trans q.symm))
    exact sameRed M (.inr a) (a.trans (rev (.inl rfl) p).symm)
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have lt : M.L u t < 5 := M.lt _ _
  unfold Red at nr
  unfold Blue
  omega

private theorem finiteDiagram (rich : Limit M A)
    (cov : ∀ z, ∃ i ∈ F, ∃ j ∈ F, Completes M (i, j) z) (G : Finset X) :
    ∃ e f : ↥F × ↥F, ∃ x t,
      Diagram M A G (e.1.val,e.2.val) (f.1.val,f.2.val) x t := by
  classical
  have inf : Set.Infinite {y | y ∉ G ∧ ∀ u ∈ G, A u ↔ Red (M.L u y)} := by
    intro fin
    obtain ⟨y,out,r⟩ := rich (G ∪ fin.toFinset)
    exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
      ⟨fun m ↦ out (Finset.mem_union_left _ m),fun u m ↦ r u (Finset.mem_union_left _ m)⟩))
  obtain ⟨y,chain,good⟩ := chainIn M inf
  have inj := chainInjective M chain
  obtain ⟨b,k,c⟩ := chain
  have split (i j : ℕ) : ∃ z, i < j → M.L (y i) z = 1 ∧ M.L z (y j) = 1 := by
    by_cases h : i < j
    · obtain ⟨z,l,r⟩ := redPath M (.inl rfl) (inj.ne h.ne) (by rw [c _ _ h]; omega)
      exact ⟨z,fun _ ↦ ⟨l,r⟩⟩
    exact ⟨y i,fun m ↦ (h m).elim⟩
  choose z path using split
  have edge (v : X) : ∃ e : ↥F × ↥F, Completes M (e.1.val,e.2.val) v := by
    obtain ⟨a,i,d,j,q⟩ := cov v
    exact ⟨(⟨a,i⟩,⟨d,j⟩),q⟩
  choose E hit using edge
  let lab (v : X) (u : ↥G) : Fin 5 := ⟨M.L u.val v,M.lt _ _⟩
  obtain ⟨g,⟨e,f,a,d⟩,inc,col⟩ := thin fun i j ↦
    (E (y i), E (z i j), lab (y i), lab (z i j))
  have eq (i) := col i (i+1) (Nat.lt_succ_self _)
  have row (u : X) (m : u ∈ G) (i) : M.L u (y (g i)) = (a ⟨u,m⟩).val :=
    congrArg (fun p ↦ (p.2.2.1 ⟨u,m⟩).val) (eq i)
  refine ⟨e,f,fun i ↦ y (g i),fun i j ↦ z (g i) (g j),
    ⟨_,k,fun i j h ↦ c _ _ (inc h)⟩,?_,?_,fun i j h ↦ path _ _ (inc h),?_⟩
  · intro i
    rw [← show E (y (g i)) = e from congrArg Prod.fst (eq i)]
    exact hit _
  · intro i j h
    rw [← show E (z (g i) (g j)) = f from congrArg (fun p ↦ p.2.1) (col i j h)]
    exact hit _
  intro u m i j h
  obtain ⟨p,q⟩ := path _ _ (inc h)
  have r := clear p q ((row u m i).trans (row u m j).symm)
  exact ⟨fun s ↦ (good (g i)).1 (s ▸ m),r.1,(row u m i).trans (row u m 0).symm,
    congrArg (fun v ↦ (v.2.2.2 ⟨u,m⟩).val) ((col i j h).trans (eq 0).symm),
    (good (g i)).2 _ m,r.2⟩

theorem Diagram.restrict {e f : X × X} {x t} {D : Finset X}
    (p : Diagram M A G e f x t) (s : D ⊆ G) :
    Diagram M A D e f x t :=
  ⟨p.chain,p.first,p.second,p.path,fun u m ↦ p.sample u (s m)⟩

/-- One pair of edges works regardless of the test or the number of
points of A included. Neither endpoint of the second edge lies in A. -/
theorem fixedEdges (rich : Limit M A)
    (cov : ∀ z, ∃ i ∈ F, ∃ j ∈ F, M.L i j = 1 ∧ M.L j z = 1 ∧ M.L z i = 1) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ u ∈ F, ∃ v ∈ F,
      M.L a b = 1 ∧ M.L u v = 1 ∧ ¬ A u ∧ ¬ A v ∧
      Disjoint ({a,b} : Set X) {u,v} ∧
      ∀ G : Finset X, ∃ x t, Diagram M A G (a, b) (u, v) x t := by
  classical
  let I := ↥F × ↥F
  let P (e f : I) (G : Finset X) :=
    ∃ x t, Diagram M A G (e.1.val,e.2.val) (f.1.val,f.2.val) x t
  have all : ∃ e f, ∀ G, P e f G := by
    by_contra! n
    choose D bad using n
    let G := Finset.univ.biUnion fun e ↦ Finset.univ.biUnion (D e)
    obtain ⟨e,f,x,t,p⟩ := finiteDiagram rich (F := F) cov G
    exact bad e f ⟨x,t,p.restrict fun _ m ↦ Finset.mem_biUnion.mpr
      ⟨e,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,m⟩⟩⟩
  obtain ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,⟨⟨u,hu⟩,⟨v,hv⟩⟩,d⟩ := all
  change ∀ G, ∃ x t, Diagram M A G (a, b) (u, v) x t at d
  obtain ⟨x,t,p⟩ := d F
  obtain ⟨ab,bx,xa⟩ := p.first 0
  obtain ⟨uv,vt,tu⟩ := p.second 0 1 (by decide)
  have avoid (w : X) (m : w ∈ F) (r : Red (M.L w (t 0 1))) :
      ¬ A w ∧ w ∉ ({a,b} : Set X) := by
    obtain ⟨_,_,_,_,hit,blue⟩ := p.sample w m 0 1 (by decide)
    have nr : ¬ Red (M.L w (x 0)) := fun h ↦ rb r (blue h) rfl
    refine ⟨fun h ↦ nr (hit.mp h),?_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl)
    · exact nr (reverseRed M (.inl xa))
    exact nr (.inl bx)
  have i := avoid u hu (reverseRed M (.inl tu))
  have j := avoid v hv (.inl vt)
  refine ⟨a,ha,b,hb,u,hu,v,hv,ab,uv,i.1,j.1,Set.disjoint_left.mpr ?_,d⟩
  intro w m n
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at n
  rcases n with rfl|rfl
  · exact i.2 m
  exact j.2 m


/-- The second family can also realize a single limit over all tests.
Its entire red support is disjoint from the first. -/
theorem disjointLimit {e f : X × X}
    (d : ∀ G : Finset X, ∃ x t, Diagram M A G e f x t) :
    ∃ B : X → Prop, Limit M B ∧ (∀ w, A w → ¬ B w) ∧
      A e.1 ∧ A e.2 ∧ B f.1 ∧ B f.2 ∧
      ∀ G : Finset X, ∃ x t, Diagram M A G e f x t ∧
        ∀ w ∈ G, ∀ i j, i < j → (B w ↔ Red (M.L w (t i j))) := by
  classical
  choose x t p using d
  obtain ⟨B,test⟩ := stabilize (M := M) (fun G ↦ t G 0 1)
  have atPoint (w : X) : ∃ G : Finset X, w ∈ G ∧ (B w ↔ Red (M.L w (t G 0 1))) := by
    obtain ⟨D,s,e⟩ := test {w}
    exact ⟨D,s (by simp),e _ (by simp)⟩
  refine ⟨B,fun G ↦ ?_,fun w a b ↦ ?_,?_,?_,?_,?_,fun G ↦ ?_⟩
  · obtain ⟨D,s,e⟩ := test G
    exact ⟨t D 0 1,fun m ↦ ((p D).sample _ (s m) 0 1 (by decide)).2.1 rfl,e⟩
  · obtain ⟨D,m,r⟩ := atPoint w
    obtain ⟨_,_,_,_,hit,blue⟩ := (p D).sample _ m 0 1 (by decide)
    exact rb (r.mp b) (blue (hit.mp a)) rfl
  · obtain ⟨D,m,_⟩ := atPoint e.1
    exact ((p D).sample _ m 0 1 (by decide)).2.2.2.2.1.mpr
      (reverseRed M (.inl ((p D).first 0).2.2))
  · obtain ⟨D,m,_⟩ := atPoint e.2
    exact ((p D).sample _ m 0 1 (by decide)).2.2.2.2.1.mpr (.inl ((p D).first 0).2.1)
  · obtain ⟨D,_,r⟩ := atPoint f.1
    exact r.mpr (reverseRed M (.inl ((p D).second 0 1 (by decide)).2.2))
  · obtain ⟨D,_,r⟩ := atPoint f.2
    exact r.mpr (.inl ((p D).second 0 1 (by decide)).2.1)
  obtain ⟨D,s,r⟩ := test G
  refine ⟨x D,t D,(p D).restrict s,fun w m i j h ↦ ?_⟩
  rw [((p D).sample _ (s m) i j h).2.2.2.1]
  exact r _ m

/-- Failure of a finite cover is equivalent to a limit whose entire
red support is independent. -/
theorem iff_no_independent_limit :
    PageCover M ↔ ¬ ∃ A : X → Prop, Limit M A ∧ Independent M A := by
  classical
  constructor
  · rintro ⟨F,cov⟩ ⟨A,lim,ind⟩
    obtain ⟨z,_,e⟩ := lim F
    obtain ⟨a,i,b,j,ab,bz,za⟩ := cov z
    exact ind a b ((e _ i).mpr (reverseRed M (.inl za))) ((e _ j).mpr (.inl bz)) (.inl ab)
  intro h
  by_contra no
  choose z out sparse using outsideCover M no
  obtain ⟨A,test⟩ := stabilize (M := M) z
  apply h
  refine ⟨A,fun G ↦ ?_,fun x y ax ay ↦ ?_⟩
  · obtain ⟨D,s,e⟩ := test G
    exact ⟨z D,fun m ↦ out D (s m),e⟩
  obtain ⟨D,s,e⟩ := test {x,y}
  exact sparse D x y ⟨s (by simp),(e _ (by simp)).mp ax⟩
    ⟨s (by simp),(e _ (by simp)).mp ay⟩

/-- A finite cover is equivalent to a finite supply of edges for
splitting the realizations of every limit. -/
theorem iff_paired :
    PageCover M ↔ ∃ F : Finset X, ∀ A : X → Prop, Limit M A →
      ∃ a ∈ F, ∃ b ∈ F, ∃ u ∈ F, ∃ v ∈ F, ∃ B : X → Prop,
        M.L a b = 1 ∧ M.L u v = 1 ∧ Limit M B ∧ (∀ w, A w → ¬ B w) ∧
        A a ∧ A b ∧ B u ∧ B v ∧
        ∀ G : Finset X, ∃ x t, Diagram M A G (a, b) (u, v) x t ∧
          ∀ w ∈ G, ∀ i j, i < j → (B w ↔ Red (M.L w (t i j))) := by
  constructor
  · rintro ⟨F,cov⟩
    refine ⟨F,fun A lim ↦ ?_⟩
    obtain ⟨a,i,b,j,u,k,v,l,ab,uv,_,_,_,d⟩ := fixedEdges lim cov
    obtain ⟨B,r⟩ := disjointLimit d
    exact ⟨a,i,b,j,u,k,v,l,B,ab,uv,r⟩
  rintro ⟨_,p⟩
  apply iff_no_independent_limit.mpr
  rintro ⟨A,lim,ind⟩
  obtain ⟨a,_,b,_,_,_,_,_,_,ab,_,_,_,ha,hb,_⟩ := p A lim
  exact ind a b ha hb (.inl ab)

/-- In particular, every rich set can be enlarged to one of the two
limits while keeping both supporting edges in the prescribed cover. -/
theorem richPair (rich : Rich M A)
    (cov : ∀ z, ∃ i ∈ F, ∃ j ∈ F, M.L i j = 1 ∧ M.L j z = 1 ∧ M.L z i = 1) :
    ∃ P Q : X → Prop, Limit M P ∧ Limit M Q ∧ (∀ w, A w → P w) ∧
      (∀ w, P w → ¬ Q w) ∧
      ∃ a ∈ F, ∃ b ∈ F, ∃ u ∈ F, ∃ v ∈ F,
        M.L a b = 1 ∧ M.L u v = 1 ∧ P a ∧ P b ∧ Q u ∧ Q v ∧
        ∀ G : Finset X, ∃ x t, Diagram M P G (a, b) (u, v) x t ∧
          ∀ w ∈ G, ∀ i j, i < j → (Q w ↔ Red (M.L w (t i j))) := by
  obtain ⟨P,lim,sub⟩ := extend rich
  obtain ⟨a,i,b,j,u,k,v,l,ab,uv,_,_,_,d⟩ := fixedEdges lim cov
  obtain ⟨Q,q,dis,r⟩ := disjointLimit d
  exact ⟨P,Q,lim,q,sub,dis,a,i,b,j,u,k,v,l,ab,uv,r⟩

end RACatalog.S0N2.RA79.PageCover
