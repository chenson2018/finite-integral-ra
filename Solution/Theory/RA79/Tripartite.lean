/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Simultaneous

/-!
# Large overlaps force complete tripartite graphs in 79₈₃

One part is a fixed finite set. The second is infinite and every finite
selection from it admits an infinite third part. Without a persistent
half-graph, two infinite parts can be fixed simultaneously.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) {A B C D : X → Prop}

/-- A prescribed first part has an infinite second part, and any finite
sample of the latter can be completed to infinitely many triangles at once. -/
def Layers (I : Finset X) :=
  ∃ T : Set X, T.Infinite ∧ (∀ x ∈ I, ∀ y ∈ T, Red (M.L x y)) ∧
    ∀ J : Finset X, ↑J ⊆ T →
      Set.Infinite {z | (∀ x ∈ I, Red (M.L x z)) ∧ ∀ y ∈ J, Red (M.L y z)}

/-- The two infinite parts are both fixed. -/
def Tripartite (I : Finset X) :=
  ∃ T U : Set X, T.Infinite ∧ U.Infinite ∧ (∀ x ∈ I, ∀ y ∈ T, Red (M.L x y)) ∧
    (∀ x ∈ I, ∀ z ∈ U, Red (M.L x z)) ∧ ∀ y ∈ T, ∀ z ∈ U, Red (M.L y z)

theorem layers_iff (I : Finset X) :
    Layers M I ↔ ∃ A, Rich M A ∧ (∀ x ∈ I, A x) ∧
      Set.Infinite {y | A y ∧ ∀ x ∈ I, Red (M.L x y)} := by
  classical
  constructor
  · rintro ⟨T,inf,r,p⟩
    refine ⟨fun x ↦ x ∈ I ∨ x ∈ T,?_,fun _ h ↦ .inl h,
      inf.mono fun y h ↦ ⟨.inr h,fun x e ↦ r x e y h⟩⟩
    intro F
    obtain ⟨z,h,out⟩ := (p (F.filter (· ∈ T)) (fun _ m ↦
      (Finset.mem_filter.mp m).2)).exists_notMem_finset F
    exact ⟨z,out,fun t m a ↦ a.elim (h.1 t) (fun e ↦ h.2 t (Finset.mem_filter.mpr ⟨m,e⟩))⟩
  rintro ⟨A,r,a,inf⟩
  refine ⟨_,inf,fun x e _ h ↦ h.2 x e,fun J sub fin ↦ ?_⟩
  obtain ⟨z,out,red⟩ := r (I ∪ J ∪ fin.toFinset)
  exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
    ⟨fun x m ↦ red x (by simp [m]) (a x m),fun y m ↦ red y (by simp [m]) (sub m).1⟩))

/-- If the second and third parts cannot both be infinite, every member
of the first part can serve as a common neighbour of the same half-graph. -/
theorem halfOfMissingPart {I : Finset X} (r : Rich M A) (a : ∀ t ∈ I, A t)
    (inf : Set.Infinite {y | A y ∧ ∀ x ∈ I, Red (M.L x y)})
    (no : ¬ Tripartite M I) (F : Finset X) :
    ∃ x y b c, HalfGraph M x y b c ∧ ∀ j, A (x j) ∧ (∀ p ∈ I, Page M (x j) (y j) p) ∧
      ∀ t ∈ F, A t → Red (M.L t (y j)) := by
  classical
  by_contra fail
  apply no
  have w : RichIn M A (fun _ ↦ True) := by
    intro F
    obtain ⟨t,out,e⟩ := r F
    exact ⟨t,out,trivial,e⟩
  obtain ⟨U,u,t,pages⟩ := localSubsets M w
    (fun _ : Unit ↦ {y | A y ∧ ∀ x ∈ I, Red (M.L x y)})
    (fun _ ↦ inf) (fun _ _ m ↦ m.1) (I ∪ F) (by
      intro _ x y b c sub half
      exact fail ⟨x,y,b,c,half,fun j ↦ ⟨(sub j).1.1,fun p hp ↦
        ⟨reverseRed M ((sub j).1.2 p hp),
          reverseRed M ((sub j).2.2 p (Finset.mem_union_left _ hp) (a _ hp))⟩,
        fun _ e ↦ (sub j).2.2 _ (Finset.mem_union_right _ e)⟩⟩)
  exact ⟨_,U,pages (),u,fun x e _ m ↦ m.1.2 x e,
    fun x e z m ↦ (t z m).2 x (Finset.mem_union_left _ e) (a x e),
    fun _ m ↦ m.2⟩

theorem Layers.simultaneous {M : code.Rep X} {I : Finset X} (h : Layers M I)
    (ne : I.Nonempty) (none : ¬ PersistentHalf M) : Tripartite M I := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨A,r,a,inf⟩ := (layers_iff M I).mp h
  by_contra no
  refine none ⟨A,p,r,a _ hp,fun F ↦ ?_⟩
  obtain ⟨x,y,b,c,g,m⟩ := halfOfMissingPart M r a inf no F
  exact ⟨x,y,b,c,g,fun j ↦ ⟨(m j).1,(m j).2.1 p hp,(m j).2.2⟩⟩

theorem layersOfMeet (r : Rich M A) (d : RichIn M D A) {I : Finset X}
    (sub : ∀ x ∈ I, D x ∧ A x) : Layers M I := by
  classical
  refine (layers_iff M I).mpr ⟨A,r,fun x e ↦ (sub x e).2,fun fin ↦ ?_⟩
  obtain ⟨y,out,a,t⟩ := d (I ∪ fin.toFinset)
  exact out (Finset.mem_union_right _ (fin.mem_toFinset.mpr
    ⟨a,fun x m ↦ t _ (Finset.mem_union_left _ m) (sub x m).1⟩))

/-- The same covering class works for every finite subset of its intersection
with D. There is no disjointness requirement on the cover. -/
theorem layersOfCover (a : Rich M A) (b : Rich M B) (c : Rich M C)
    (cover : ∀ x, A x ∨ B x ∨ C x) (d : Rich M D) :
    (∀ I : Finset X, (∀ x ∈ I, D x ∧ A x) → Layers M I) ∨
    (∀ I : Finset X, (∀ x ∈ I, D x ∧ B x) → Layers M I) ∨
    (∀ I : Finset X, (∀ x ∈ I, D x ∧ C x) → Layers M I) := by
  rcases locate M cover d with h | h | h
  · exact .inl (fun _ ↦ layersOfMeet M a h)
  · exact .inr (.inl (fun _ ↦ layersOfMeet M b h))
  · exact .inr (.inr (fun _ ↦ layersOfMeet M c h))

/-- Every selection in the intersection extends to the indicated diagram. -/
def ExtendsMeet (A B : X → Prop) :=
  ∀ I : Finset X, (∀ x ∈ I, A x ∧ B x) → Layers M I

theorem ExtendsMeet.symm {M : code.Rep X} (h : ExtendsMeet M A B) : ExtendsMeet M B A :=
  fun I s ↦ h I fun x e ↦ (s x e).symm

theorem extendsTwo (a : Rich M A) (b : Rich M B) (c : Rich M C)
    (cover : ∀ x, A x ∨ B x ∨ C x) :
    (ExtendsMeet M A B ∧ ExtendsMeet M A C) ∨
    (ExtendsMeet M B A ∧ ExtendsMeet M B C) ∨
    (ExtendsMeet M C A ∧ ExtendsMeet M C B) := by
  have ab : ExtendsMeet M A B ∨ ExtendsMeet M A C := by
    rcases layersOfCover M a b c cover a with h | h
    · exact .inl fun I s ↦ h I fun x e ↦ ⟨(s x e).1,(s x e).1⟩
    exact h
  have bc : ExtendsMeet M B A ∨ ExtendsMeet M B C := by
    rcases layersOfCover M a b c cover b with h | h | h
    · exact .inl h
    · exact .inl fun I s ↦ h I fun x e ↦ ⟨(s x e).1,(s x e).1⟩
    exact .inr h
  have ca : ExtendsMeet M C A ∨ ExtendsMeet M C B := by
    rcases layersOfCover M a b c cover c with h | h | h
    · exact .inl h
    · exact .inr h
    exact .inl fun I s ↦ h I fun x e ↦ ⟨(s x e).1,(s x e).1⟩
  rcases ab with h | h
  · exact ca.elim (fun k ↦ .inl ⟨h,k.symm⟩) (fun k ↦ .inr (.inl ⟨h.symm,k.symm⟩))
  exact bc.elim (fun k ↦ .inl ⟨k.symm,h⟩) (fun k ↦ .inr (.inr ⟨h.symm,k.symm⟩))

/-- One finite enlargement works for all triples of fresh red neighbourhoods
covering it. Two overlaps on the original sample extend to layers. -/
theorem layerTest (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ a b c, a ∉ G → b ∉ G → c ∉ G →
      (∀ x ∈ G, Red (M.L x a) ∨ Red (M.L x b) ∨ Red (M.L x c)) →
      let E := fun z w ↦ ExtendsMeet M (Trace M F z) (Trace M F w)
      (E a b ∧ E a c) ∨ (E b a ∧ E b c) ∨ (E c a ∧ E c b) := by
  obtain ⟨G,fg,test⟩ := coverTest M F
  refine ⟨G,fg,fun a b c oa ob oc cov ↦ ?_⟩
  obtain ⟨A,B,C,ra,rb,rc,all,ea,eb,ec⟩ := test a b c oa ob oc cov
  have lift {P Q : X → Prop} {z w} (e : ∀ x ∈ F, P x ↔ Red (M.L x z))
      (g : ∀ x ∈ F, Q x ↔ Red (M.L x w)) (h : ExtendsMeet M P Q) :
      ExtendsMeet M (Trace M F z) (Trace M F w) := by
    intro I s
    exact h I fun x m ↦ ⟨(e x (s x m).1.1).mpr (s x m).1.2,
      (g x (s x m).2.1).mpr (s x m).2.2⟩
  rcases extendsTwo M ra rb rc all with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact .inl ⟨lift ea eb h,lift ea ec k⟩
  · exact .inr (.inl ⟨lift eb ea h,lift eb ec k⟩)
  exact .inr (.inr ⟨lift ec ea h,lift ec eb k⟩)

/-- Two half-graphs on the same first chain, with the other two chains
completely red to each other. -/
def DoubleHalf (E : Finset X) :=
  ∃ x y z a b c d, HalfGraph M x y a b ∧ HalfGraph M x z c d ∧
    (∀ i j, Red (M.L (y i) (z j))) ∧ ∀ i, x i ∉ E ∧ y i ∉ E ∧ z i ∉ E

theorem DoubleHalf.parts {M : code.Rep X} {E : Finset X} (h : DoubleHalf M E) :
    ∃ S : Set X, S.Infinite ∧ ∀ I : Finset X, ↑I ⊆ S → Tripartite M I := by
  classical
  obtain ⟨x,y,z,_,_,_,_,p,q,r,_⟩ := h
  refine ⟨_,Set.infinite_range_of_injective (chainInjective M p.left),fun I sub ↦ ?_⟩
  choose! f e using fun t (ht : t ∈ I) ↦ show ∃ i, x i = t from sub ht
  let k := I.sup f
  have lt (t) (ht : t ∈ I) (j) : f t ≤ k+j :=
    le_trans (Finset.le_sup (f := f) ht) (Nat.le_add_right _ _)
  have inc : Function.Injective (fun j ↦ k+j) := fun _ _ h ↦ Nat.add_left_cancel h
  refine ⟨_,_,Set.infinite_range_of_injective ((chainInjective M p.right).comp inc),
    Set.infinite_range_of_injective ((chainInjective M q.right).comp inc),?_,?_,?_⟩
  · rintro t ht _ ⟨j,rfl⟩
    rw [← e t ht]
    exact (p.redIff _ _).mpr (lt t ht j)
  · rintro t ht _ ⟨j,rfl⟩
    rw [← e t ht]
    exact (q.redIff _ _).mpr (lt t ht j)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact r _ _

private def TwoChains (x y : ℕ → X) (t : X) :=
  t ∈ Set.range x ∨ t ∈ Set.range y

private theorem eventualContact {x y z : ℕ → X}
    (xz : ∀ i j, i ≤ j → Red (M.L (x i) (z j)))
    (yz : ∀ i j, i ≤ j → Red (M.L (y i) (z j))) (F : Finset X) :
    ∃ k, ∀ j, k ≤ j → ∀ t ∈ F, TwoChains x y t → Red (M.L t (z j)) := by
  classical
  have bound (t : X) : ∃ k, ∀ j, k ≤ j → TwoChains x y t → Red (M.L t (z j)) := by
    by_cases h : TwoChains x y t
    · rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact ⟨i,fun j e _ ↦ xz _ _ e⟩
      exact ⟨i,fun j e _ ↦ yz _ _ e⟩
    exact ⟨0,fun _ _ e ↦ (h e).elim⟩
  choose k get using bound
  exact ⟨F.sup k,fun j e t m ↦ get t j (le_trans (Finset.le_sup m) e)⟩

private theorem richChains {x y z : ℕ → X} (bz : BlueChain M z)
    (xz : ∀ i j, i ≤ j → Red (M.L (x i) (z j)))
    (yz : ∀ i j, i ≤ j → Red (M.L (y i) (z j))) : Rich M (TwoChains x y) := by
  intro F
  obtain ⟨k,u⟩ := eventualContact M xz yz F
  have inc : Function.Injective (fun j ↦ k+j) := fun _ _ h ↦ Nat.add_left_cancel h
  obtain ⟨_,⟨j,rfl⟩,out⟩ :=
    (Set.infinite_range_of_injective ((chainInjective M bz).comp inc)).exists_notMem_finset F
  exact ⟨_,out,u (k+j) (Nat.le_add_right _ _)⟩

private theorem linkedChains {x y : ℕ → X} (bx : BlueChain M x) (by' : BlueChain M y)
    (r : Rich M (TwoChains x y)) (all : ∀ i j, Red (M.L (x i) (y j))) :
    ∃ A, Rich M A ∧ (LinkedCentres M A).Infinite := by
  have ix := Set.infinite_range_of_injective (chainInjective M bx)
  have iy := Set.infinite_range_of_injective (chainInjective M by')
  have cy : y 0 ∈ Centres M (TwoChains x y) :=
    ⟨.inr ⟨0,rfl⟩,ix.mono (by
      rintro _ ⟨j,rfl⟩
      exact ⟨.inl ⟨j,rfl⟩,reverseRed M (all j 0)⟩)⟩
  refine ⟨_,r,ix.mono ?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨⟨.inl ⟨i,rfl⟩,iy.mono ?_⟩,y 0,cy,all i 0⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨.inr ⟨j,rfl⟩,all i j⟩

/-- A half-graph between the second and third chains persists with x₀
as anchor. Otherwise the second and third chains are completely red
to one another, so either one can supply pages for the other two. -/
theorem localNesting (none : ¬ PersistentHalf M) (nest : Nested M) (E : Finset X) :
    (∃ A, Rich M A ∧ (LinkedCentres M A).Infinite) ∨ DoubleHalf M E := by
  obtain ⟨A,T,r,sub,inf,s⟩ := nest
  obtain ⟨x,y,z,t,bx,by',bz,xy,xz,yz⟩ := nestedTables M r sub inf s E
  have rich := richChains M bz xz.upper yz.upper
  have full : ∀ i j, Red (M.L (y i) (z j)) := by
    rcases splitTable M by' bz yz with done | ⟨a,b,h⟩
    · exact done
    exfalso
    refine none ⟨_,x 0,rich,.inl ⟨0,rfl⟩,fun F ↦ ?_⟩
    obtain ⟨k,ok⟩ := eventualContact M xz.upper yz.upper F
    let g (i : ℕ) := k+i
    have inc : StrictMono g := fun _ _ m ↦ Nat.add_lt_add_left m _
    have tail {u} (bu : BlueChain M u) : BlueChain M (u ∘ g) := by
      obtain ⟨d,v,e⟩ := bu
      exact ⟨_,v,fun _ _ lt ↦ e _ _ (inc lt)⟩
    refine ⟨y ∘ g,z ∘ g,a,b,⟨tail by',tail bz,h.red,h.blue,
      fun _ _ le ↦ h.early _ _ (inc.monotone le),fun _ _ lt ↦ h.late _ _ (inc lt)⟩,?_⟩
    exact fun j ↦ ⟨.inr ⟨g j,rfl⟩,⟨reverseRed M (xy.upper 0 (g j) (Nat.zero_le _)),
      reverseRed M (xz.upper 0 (g j) (Nat.zero_le _))⟩,ok _ (Nat.le_add_right k j)⟩
  rcases splitTable M bx by' xy with all | ⟨a,b,p⟩
  · exact .inl (linkedChains M bx by' rich all)
  rcases splitTable M bx bz xz with all | ⟨c,d,q⟩
  · exact .inl (linkedChains M bx bz
      (richChains M by' xy.upper (fun i j _ ↦ reverseRed M (full j i))) all)
  exact .inr ⟨x,y,z,a,b,c,d,p,q,full,fun i ↦ (t i).2.2⟩

theorem localAlternatives [Nonempty X] :
    PersistentHalf M ∨ InfiniteAlternatives M ∨ ∀ E, DoubleHalf M E := by
  by_cases h : PersistentHalf M
  · exact .inl h
  right
  by_cases a : InfiniteAlternatives M
  · exact .inl a
  right
  intro E
  have no : ¬ ∃ A, Rich M A ∧ (LinkedCentres M A).Infinite := by
    rintro ⟨A,r,i⟩
    exact a (alternativesOfLinked M h r i)
  exact (localNesting M h ((linkedOrNested M).resolve_right no) E).resolve_left no

/-- The rich set is common to infinitely many roots. Each root has an
infinite biclique or persistent half-graphs in its red neighbourhood. -/
theorem rootDiagrams [Nonempty X] :
    ∃ A, Rich M A ∧ Set.Infinite {p | A p ∧ (Tripartite M {p} ∨ PersistentAt M A p)} := by
  obtain ⟨A,r,inf⟩ := manyCentres M
  refine ⟨A,r,?_⟩
  apply inf.mono
  intro p h
  refine ⟨h.1,or_iff_not_imp_left.mpr fun no F ↦ ?_⟩
  have a : ∀ t ∈ ({p} : Finset X), A t := by simpa using h.1
  have i : Set.Infinite {y | A y ∧ Red (M.L p y)} := h.2
  obtain ⟨x,y,b,c,g,m⟩ := halfOfMissingPart M r a (by simpa using i) no F
  exact ⟨x,y,b,c,g,fun j ↦ ⟨(m j).1,(m j).2.1 p (Finset.mem_singleton_self _),(m j).2.2⟩⟩

theorem catalogRootDiagrams {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ A, Rich R A ∧ Set.Infinite {p | A p ∧ (Tripartite R {p} ∨ PersistentAt R A p)} := by
  have : Nonempty X := ⟨root⟩
  exact rootDiagrams _

theorem catalogLocalAlternatives {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    PersistentHalf R ∨ InfiniteAlternatives R ∨ ∀ E, DoubleHalf R E := by
  have : Nonempty X := ⟨root⟩
  exact localAlternatives _

end RACatalog.S0N2.RA79
