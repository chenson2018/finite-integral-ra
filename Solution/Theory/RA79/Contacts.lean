/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Uniform

/-!
# Common contacts of lower realizations

If at every stage we can choose a common red neighbour outside the wall,
a later realization sees it in blue. This gives a half-graph. Thus finitely
many realizations suffice to force every common contact into the wall.
The same argument with fixed signs produces a staircase.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

/-- The property Q can be required while realizing the frame in L. -/
def Often (Q : X → Prop) :=
  ∀ F : Finset X, ∃ x, P.L x ∧ Q x ∧ ∀ t ∈ F, M.L t x = P.f t

private theorem compareTest (Q : X → Prop) (often : P.Often Q)
    (D : X → X → Prop) (T : X → Prop)
    (diff : ∀ x y, D x y → T y → M.L y x ≠ P.f y)
    (bad : ∀ E : Finset X, ∃ y, T y ∧ ∀ x ∈ E, P.L x → Q x → D x y) :
    ∃ (x y : ℕ → X) (a b : ℕ), BlueChain M x ∧ BlueChain M y ∧
      (∀ i, P.L (x i) ∧ Q (x i) ∧ T (y i)) ∧
      (∀ i j, i ≤ j → D (x i) (y j) ∧ M.L (x i) (y j) = a) ∧
      ∀ i j, j < i → M.L (y j) (x i) = b ∧ P.f (y j) = b := by
  classical
  let good (p : X × X) := P.L p.1 ∧ Q p.1 ∧ T p.2 ∧ D p.1 p.2
  let rel (p q : X × X) :=
    D p.1 q.2 ∧ M.L p.2 q.1 = P.f p.2 ∧ M.L p.1 q.1 = P.b ∧ p.2 ≠ q.2
  have more (F : Finset (X × X)) (g : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, rel p q := by
    let E := F.image Prod.fst ∪ F.image Prod.snd
    obtain ⟨x,l,q,e⟩ := often E
    obtain ⟨y,t,d⟩ := bad (insert x E)
    have xy := d x (by simp) l q
    refine ⟨(x,y),⟨l,q,t,xy⟩,fun p hp ↦ ?_⟩
    have u : p.1 ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    have v : p.2 ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have i := g p hp
    refine ⟨d _ (Finset.mem_insert_of_mem u) i.1 i.2.1,e _ v,
      (e _ u).trans (P.fl _ i.1),?_⟩
    intro same
    exact diff x y xy t (e y ((show p.2 = y from same) ▸ v))
  obtain ⟨p,g,r⟩ := exists_seq_of_forall_finset_exists good rel more
  let c (u v : X) : Fin 5 := ⟨M.L u v,M.lt _ _⟩
  obtain ⟨k,⟨a,b,d⟩,inc,s⟩ := thin fun i j ↦
    (c (p i).1 (p j).2,c (p i).2 (p j).1,c (p i).2 (p j).2)
  let x i := (p (k (2*i))).1
  let y i := (p (k (2*i+1))).2
  have yy (i j) (lt : i < j) : M.L (y i) (y j) = d.val :=
    congrArg (fun z ↦ z.2.2.val) (s (2*i+1) (2*j+1) (by omega))
  have bd : d.val = 3 ∨ d.val = 4 := by
    have nz : d.val ≠ 0 := fun e ↦
      (r _ _ (inc (show 2*0+1 < 2*1+1 by decide))).2.2.2
        ((M.eq_zero_iff _ _).mp ((yy 0 1 (by decide)).trans e))
    have nr : ¬ Red d.val := fun red ↦
      comparable M red (yy 0 1 (by decide)) (yy 0 2 (by decide))
        (by rw [yy 1 2 (by decide)]; exact red)
    unfold Red at nr
    omega
  refine ⟨x,y,a.val,b.val,⟨_,P.blue,fun i j lt ↦
    (r _ _ (inc (show 2*i < 2*j by omega))).2.2.1⟩,⟨_,bd,yy⟩,
    fun i ↦ ⟨(g _).1,(g _).2.1,(g _).2.2.1⟩,?_,?_⟩
  · intro i j le
    have l : 2*i < 2*j+1 := by omega
    exact ⟨(r _ _ (inc l)).1,congrArg (fun z ↦ z.1.val) (s _ _ l)⟩
  · intro i j lt
    have l : 2*j+1 < 2*i := by omega
    have eq : M.L (y j) (x i) = b.val := congrArg (fun z ↦ z.2.1.val) (s _ _ l)
    exact ⟨eq,(r _ _ (inc l)).2.1.symm.trans eq⟩

variable (none : ∀ x y a b, ¬ HalfGraph M x y a b)

include none in
/-- The tuple can be chosen inside any prescribed family of arbitrarily
accurate realizations. Its common red neighbourhood lies in the wall. -/
theorem commonContactTest {Q : X → Prop} (often : P.Often Q) :
    ∃ E : Finset X, ∀ y, (∀ x ∈ E, P.L x → Q x → Red (M.L x y)) → P.W y := by
  by_contra! bad
  obtain ⟨x,y,a,b,u,v,t,r,s⟩ := P.compareTest Q often (fun x y ↦ Red (M.L x y))
    (fun y ↦ ¬ P.W y) (by
      intro x y red ny e
      have rev := reverseRed M red
      rw [e] at rev
      have := P.blue
      unfold Red at rev
      rcases P.cover y with l | h | w
      · rw [P.fl _ l] at rev; omega
      · rw [P.fh _ h] at rev; omega
      · exact ny w) (by
        intro E
        obtain ⟨y,d,t⟩ := bad E
        exact ⟨y,t,d⟩)
  have blue : b = 3 ∨ b = 4 := by
    rw [← (s 1 0 (by decide)).2]
    have := P.blue
    rcases P.cover (y 0) with l|h|w
    · rw [P.fl _ l]; omega
    · rw [P.fh _ h]; omega
    · exact ((t 0).2.2 w).elim
  exact none x y a (7-b) ⟨u,v,by rw [← (r 0 0 le_rfl).2]; exact (r 0 0 le_rfl).1,
    by omega,fun i j le ↦ (r i j le).2,fun i j lt ↦ flip M blue (s _ _ lt).1⟩

include none in
/-- Every finite subset of L has infinitely many common red neighbours
in W, so any finite selection of red edges in L has common cyclic completers there. -/
theorem richInWall : RichIn M P.L P.W := by
  classical
  obtain ⟨E,test⟩ := P.commonContactTest none (Q := fun _ ↦ True) (by
    intro F
    obtain ⟨x,l,e⟩ := P.frequent F
    exact ⟨x,l,trivial,e⟩)
  intro F
  obtain ⟨y,out,r⟩ := P.richL (E ∪ F)
  exact ⟨y,fun t ↦ out (Finset.mem_union_right _ t),
    test y (fun x h l _ ↦ r x (Finset.mem_union_left _ h) l),
    fun x h ↦ r x (Finset.mem_union_right _ h)⟩

variable (noStair : ∀ x y a, ¬ Staircase M x y a)

include noStair in
/-- If common red contacts have the same sign from arbitrarily accurate
realizations, finitely many suffice to exclude that sign from the column. -/
theorem signedContactTest {Q : X → Prop} (often : P.Often Q) {a : ℕ} (ra : Red a) :
    ∃ E : Finset X, ∀ y, (∀ x ∈ E, P.L x → Q x → M.L x y = a) → P.f y ≠ a := by
  by_contra! bad
  obtain ⟨x,y,b,c,u,v,t,r,s⟩ := P.compareTest Q often (fun x y ↦ M.L x y = a)
    (fun y ↦ P.f y = a) (by
      intro x y xy f
      rw [M.L_conv sound.lawful x y,xy,f]
      rcases ra with rfl|rfl <;> decide) (by
        intro E
        obtain ⟨y,d,t⟩ := bad E
        exact ⟨y,t,d⟩)
  exact noStair x y a ⟨u,v,ra,fun i j le ↦ (r i j le).1,
    fun i j lt ↦ (s i j lt).1.trans ((s i j lt).2.symm.trans (t j).2.2)⟩

/-- A red edge in L oriented towards x in direction a. -/
def Incoming (x : X) (a : ℕ) := ∃ g, P.L g ∧ M.L g x = a

include none noStair in
theorem signedWallTest {a : ℕ} (ra : Red a) (p : P.Often (fun x ↦ P.Incoming x a)) :
    ∃ F : Finset X, ∀ y, (∀ x ∈ F, P.L x → Red (M.L x y)) → P.W y ∧ P.f y ≠ a := by
  classical
  obtain ⟨A,u⟩ := P.commonContactTest none p
  obtain ⟨B,v⟩ := P.signedContactTest noStair p ra
  let C := B.filter (fun x ↦ P.L x ∧ P.Incoming x a)
  have pick (x) (m : x ∈ C) : ∃ g, P.L g ∧ M.L g x = a :=
    (Finset.mem_filter.mp m).2.2
  choose! g h using pick
  refine ⟨A ∪ B ∪ B.image g,fun y r ↦ ⟨u y (fun x i l _ ↦ r x (by simp [i]) l),v y ?_⟩⟩
  intro x i l b
  obtain ⟨z,e⟩ := h x (Finset.mem_filter.mpr ⟨i,l,b⟩)
  have xy := r x (by simp [i]) l
  have gy := r (g x) (Finset.mem_union_right _ (Finset.mem_image_of_mem g i)) z
  rcases ra with rfl|rfl
  · exact (redTriangle M e gy xy).1
  · have rev : M.L x (g x) = 1 := by rw [M.L_conv sound.lawful (g x) x,e]; rfl
    rw [M.L_conv sound.lawful y x,(redTriangle M rev xy gy).2]
    rfl

include none noStair in
/-- The sign of every red contact into H is fixed simultaneously at all
sufficiently accurate lower points. Common completers of red edges in L
can be taken from a single signed part of the wall. -/
theorem fixedSign : ∃ a, Red a ∧ RichIn M P.L (fun y ↦ P.W y ∧ P.f y ≠ a) ∧
    ∃ F : Finset X, ∀ x, P.L x → (∀ t ∈ F, M.L t x = P.f t) →
      P.Incoming x a ∧ (∃ h, P.H h ∧ M.L x h = a) ∧
      (∀ h, P.H h → Red (M.L x h) → M.L x h = a) ∧
      ∀ g, P.L g → Red (M.L x g) → M.L g x = a := by
  classical
  obtain ⟨E,unif⟩ := P.uniformTest none
  have ex : ∃ a, Red a ∧ P.Often (fun x ↦ P.Incoming x a) := by
    by_contra! bad
    unfold Often at bad
    push Not at bad
    obtain ⟨A,u⟩ := bad 1 (.inl rfl)
    obtain ⟨B,v⟩ := bad 2 (.inr rfl)
    obtain ⟨x,l,e⟩ := P.frequent (E ∪ A ∪ B)
    obtain ⟨a,r,_,i,_⟩ := unif x l (fun t h ↦ e _ (by simp [h]))
    rcases r with rfl|rfl
    · obtain ⟨t,h,n⟩ := u x l i
      exact n (e _ (by simp [h]))
    · obtain ⟨t,h,n⟩ := v x l i
      exact n (e _ (by simp [h]))
  obtain ⟨a,r,o⟩ := ex
  obtain ⟨A,s⟩ := P.signedWallTest none noStair r o
  have rich : RichIn M P.L (fun y ↦ P.W y ∧ P.f y ≠ a) := by
    intro F
    obtain ⟨y,out,m⟩ := P.richL (A ∪ F)
    exact ⟨y,fun t ↦ out (Finset.mem_union_right _ t),
      s y (fun x i ↦ m x (Finset.mem_union_left _ i)),
      fun x i ↦ m x (Finset.mem_union_right _ i)⟩
  refine ⟨a,r,rich,?_⟩
  by_contra! bad
  let b := 3-a
  have rb : Red b := by unfold Red at *; dsimp [b]; omega
  have ob : P.Often (fun x ↦ P.Incoming x b) := by
    intro F
    obtain ⟨x,l,e,n⟩ := bad (E ∪ F)
    obtain ⟨d,t,h,i,m,k⟩ := unif x l (fun z u ↦ e _ (Finset.mem_union_left _ u))
    have db : d = b := by
      by_contra diff
      have da : d = a := by unfold Red at t r; unfold b at diff; omega
      subst d
      obtain ⟨g,lg,red,ne⟩ := n i h m
      exact ne (k g lg red)
    subst d
    exact ⟨x,l,i,fun z u ↦ e _ (Finset.mem_union_right _ u)⟩
  obtain ⟨B,t⟩ := P.signedWallTest none noStair rb ob
  obtain ⟨y,_,⟨w,ne⟩,m⟩ := rich B
  have := (t y m).2
  have f := P.fw y w
  unfold b at this
  unfold Red at r f
  omega

include none in
/-- A single witness in all the walls works for every point of the chosen
finite subset of A. Each frame need only admit realizations inside A. -/
theorem richInCommonWalls {ι : Type*} [Finite ι] (Q : ι → Frame M) {A : X → Prop}
    (rich : Rich M A) (often : ∀ i, (Q i).Often A) :
    RichIn M A (fun y ↦ ∀ i, (Q i).W y) := by
  classical
  let := Fintype.ofFinite ι
  choose E test using fun i ↦ (Q i).commonContactTest none (often i)
  intro F
  obtain ⟨y,out,r⟩ := rich (F ∪ Finset.univ.biUnion E)
  refine ⟨y,fun t ↦ out (Finset.mem_union_left _ t),fun i ↦ test i y ?_,
    fun x h ↦ r x (Finset.mem_union_left _ h)⟩
  exact fun x e _ ↦ r x (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,e⟩))

/-- At a shared wall point, all frames with a given column sign have
common extremes in both directions. The sides use the original blue order. -/
theorem commonExtremes {ι : Type*} [Finite ι] (Q : ι → Frame M) {y : X}
    {a : ℕ} (ra : Red a) (F : Finset X) :
    ∃ l h, M.L y l = a ∧ M.L y h = a ∧ M.L l h = 3 ∧
      (∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 4) ∧
      (∀ t ∈ F, Red (M.L t h) ∨ M.L t h = 3) ∧
      ∀ i, (Q i).f y = a → (Q i).forward.L l ∧ (Q i).forward.H h := by
  classical
  let R := fun i : {i // (Q i).f y = a} ↦ (Q i.val).forward
  have miss (i) (z) (w : (R i).W z) (yz : M.L y z = a) : False := by
    obtain ⟨x,_,e⟩ := (Q i.val).frequent {y,z}
    exact comparable M ra yz ((e y (by simp)).trans i.property)
      (by rw [e z (by simp)]; exact (Q i.val).fw _ w)
  obtain ⟨l,h,u,v,b,s,t,all⟩ := Partition.simultaneous R F ra miss
  exact ⟨l,h,u,v,b,s,t,fun i e ↦ all ⟨i,e⟩⟩

include none in
/-- A finite family with arbitrarily accurate realizations in one rich
set splits into two subfamilies. Within each, both the common lower side
and the common upper side are infinite. -/
theorem twoGroups {ι : Type*} [Finite ι] (Q : ι → Frame M) {A : X → Prop}
    (rich : Rich M A) (often : ∀ i, (Q i).Often A) :
    ∃ c : ι → ℕ, (∀ i, Red (c i)) ∧ ∀ a, Red a →
      Set.Infinite {l | ∀ i, c i = a → (Q i).forward.L l} ∧
      Set.Infinite {h | ∀ i, c i = a → (Q i).forward.H h} := by
  classical
  obtain ⟨y,_,w,_⟩ := richInCommonWalls none Q rich often ∅
  refine ⟨fun i ↦ (Q i).f y,fun i ↦ (Q i).fw _ (w i),fun a ra ↦ ?_⟩
  constructor
  · intro fin
    obtain ⟨l,_,_,_,_,bot,_,g⟩ := commonExtremes Q (y := y) ra fin.toFinset
    have bad := bot l (fin.mem_toFinset.mpr (fun i d ↦ (g i d).1))
    rw [M.L_self] at bad
    unfold Red at bad
    omega
  · intro fin
    obtain ⟨_,h,_,_,_,_,top,g⟩ := commonExtremes Q (y := y) ra fin.toFinset
    have bad := top h (fin.mem_toFinset.mpr (fun i d ↦ (g i d).2))
    rw [M.L_self] at bad
    unfold Red at bad
    omega

include none in
/-- Of any three such frames, some pair has infinitely many common
lower points and infinitely many common upper points. -/
theorem threeFrames (Q : Fin 3 → Frame M) {A : X → Prop}
    (rich : Rich M A) (often : ∀ i, (Q i).Often A) :
    ∃ i j, i ≠ j ∧
      Set.Infinite {l | (Q i).forward.L l ∧ (Q j).forward.L l} ∧
      Set.Infinite {h | (Q i).forward.H h ∧ (Q j).forward.H h} := by
  obtain ⟨c,r,s⟩ := twoGroups none Q rich often
  have hit : ∃ i j, i ≠ j ∧ c i = c j := by
    have eq : c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
      unfold Red at r
      have := r 0
      have := r 1
      have := r 2
      omega
    rcases eq with t | t | t
    · exact ⟨0,1,by decide,t⟩
    · exact ⟨0,2,by decide,t⟩
    · exact ⟨1,2,by decide,t⟩
  obtain ⟨i,j,n,e⟩ := hit
  obtain ⟨low,high⟩ := s _ (r i)
  refine ⟨i,j,n,?_,?_⟩
  · apply low.mono
    intro l h
    simp only [Set.mem_ofPred_eq] at h
    exact ⟨h i rfl,h j e.symm⟩
  · apply high.mono
    intro l h
    simp only [Set.mem_ofPred_eq] at h
    exact ⟨h i rfl,h j e.symm⟩

end RACatalog.S0N2.RA79.Frame
