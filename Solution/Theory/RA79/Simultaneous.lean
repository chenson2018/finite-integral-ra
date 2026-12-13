/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Joint
public import Solution.Theory.RA79.Contacts

/-!
# Infinite sets of alternative completions in the absence of half-graphs

Given finitely many infinite subsets of a rich set, we can select an
infinite subset of each, with one infinite set of pages common to all the
selections simultaneously. Apply this to the neighbourhoods of the ends
of any finite family of edges joining centres.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

private theorem arrayBlue (x : ℕ → X) {b : Fin 5} (nz : 0 < b.val)
    (e : ∀ i j, i < j → M.L (x i) (x j) = b.val) : BlueChain M x := by
  have nr : ¬ Red b.val := fun r ↦ comparable M r (e 0 1 (by decide)) (e 0 2 (by decide))
    (by rw [e 1 2 (by decide)]; exact r)
  exact ⟨_,by unfold Red at nr; omega,e⟩

variable (none : ∀ x y a b, ¬ HalfGraph M x y a b)

/-- Choose all the infinite subsets before taking the common pages.
The common pages must also be red to every point of A in the finite test E. -/
theorem localSubsets {ι : Type*} [Finite ι] {A B : X → Prop}
    (r : RichIn M A B) (T : ι → Set X) (inf : ∀ i, (T i).Infinite)
    (sub : ∀ i, ∀ t ∈ T i, A t) (E : Finset X)
    (ok : ∀ i x y a b, (∀ j, x j ∈ T i ∧ B (y j) ∧ ∀ t ∈ E, A t → Red (M.L t (y j))) →
      ¬ HalfGraph M x y a b) :
    ∃ U : Set X, U.Infinite ∧ (∀ z ∈ U, B z ∧ ∀ x ∈ E, A x → Red (M.L x z)) ∧
      ∀ i, Set.Infinite {t | t ∈ T i ∧ ∀ z ∈ U, Red (M.L t z)} := by
  classical
  let := Fintype.ofFinite ι
  let good (p : Option ι → X) :=
    (∀ i, p (some i) ∈ T i) ∧ B (p Option.none) ∧ ∀ x ∈ E, A x → Red (M.L x (p Option.none))
  let rel (p q : Option ι → X) := (∀ i j, p i ≠ q j) ∧
    ∀ i, Red (M.L (p (some i)) (q Option.none))
  have more (F : Finset (Option ι → X)) (g : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, rel p q := by
    let G := E ∪ F.biUnion (fun p ↦ Finset.univ.image p)
    choose t a b using fun i ↦ (inf i).exists_notMem_finset G
    obtain ⟨z,out,bz,m⟩ := r G
    let q := fun u : Option ι ↦ Option.elim u z t
    have fresh (u) : q u ∉ G := by cases u with
      | none => exact out
      | some i => exact b i
    refine ⟨q,⟨a,bz,fun x e ↦ m x (Finset.mem_union_left _ e)⟩,fun p h ↦ ?_⟩
    have mem (i) : p i ∈ G := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p,h,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    exact ⟨fun i j e ↦ fresh j (e ▸ mem i),fun i ↦ m _ (mem _) (sub _ _ ((g p h).1 i))⟩
  obtain ⟨p,g,s⟩ := exists_seq_of_forall_finset_exists good rel more
  let c (i j : ℕ) (u v : Option ι) : Fin 5 := ⟨M.L (p i u) (p j v),M.lt _ _⟩
  obtain ⟨k,d,inc,hom⟩ := thin c
  let q (u : Option ι) (i : ℕ) := p (k i) u
  have eq (u v) (i j : ℕ) (lt : i < j) : M.L (q u i) (q v j) = (d u v).val :=
    congrArg (fun f ↦ (f u v).val) (hom i j lt)
  have nz (u v) : 0 < (d u v).val := Nat.pos_of_ne_zero fun e ↦
    (s _ _ (inc (show 0 < 1 by decide))).1 u v
      ((M.eq_zero_iff _ _).mp ((eq u v 0 1 (by decide)).trans e))
  have blue (u) := arrayBlue M (q u) (nz u u) (eq u u)
  have inj (u) : Function.Injective (q u) := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact ((s _ _ (inc h)).1 u u e).elim
    · exact h
    exact ((s _ _ (inc h)).1 u u e.symm).elim
  let N : Option ι := Option.none
  have back (i) : Red (d N (some i)).val := by
    by_contra bad
    have rev : (d N (some i)).val = 3 ∨ (d N (some i)).val = 4 := by
      have := nz N (some i)
      unfold Red at bad
      omega
    have sub (u) (l : ℕ) : BlueChain M (fun j ↦ q u (2*j+l)) := by
      obtain ⟨b,bb,e⟩ := blue u
      exact ⟨_,bb,fun j k h ↦ e _ _ (by omega)⟩
    have red : Red (d (some i) N).val := by
      rw [← eq _ _ 0 1 (by decide)]
      exact (s _ _ (inc (show 0 < 1 by decide))).2 i
    apply ok i (fun j ↦ q (some i) (2*j+0)) (fun j ↦ q N (2*j+1))
      (d (some i) N).val (7-(d N (some i)).val) (fun j ↦ ⟨(g _).1 i,(g _).2⟩)
    exact ⟨sub _ 0,sub _ 1,red,by omega,fun j l le ↦ eq _ _ _ _ (by omega),
      fun j l lt ↦ flip M rev (eq N (some i) (2*l+1) (2*j+0) (by omega))⟩
  let z := fun j ↦ q N (2*j+1)
  refine ⟨Set.range z,Set.infinite_range_of_injective ((inj N).comp
    (show Function.Injective (fun j : ℕ ↦ 2*j+1) from fun i j e ↦ by dsimp at e; omega)),?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact (g _).2
  intro i
  have a : Function.Injective (fun j : ℕ ↦ 2*j) := fun j k e ↦ by dsimp at e; omega
  apply (Set.infinite_range_of_injective ((inj (some i)).comp a)).mono
  rintro _ ⟨j,rfl⟩
  refine ⟨(g _).1 i,?_⟩
  rintro _ ⟨l,rfl⟩
  rcases le_or_gt j l with h | h
  · exact (s _ _ (inc (show 2*j < 2*l+1 by omega))).2 i
  exact reverseRed M (by
    change Red (M.L (q N (2*l+1)) (q (some i) (2*j)))
    rw [eq _ _ _ _ (by omega)]
    exact back i)

include none in
/-- Choose all the infinite subsets before taking the common pages.
The common pages must also be red to every point of A in the finite test E. -/
theorem simultaneousSubsets {ι : Type*} [Finite ι] {A B : X → Prop}
    (r : RichIn M A B) (T : ι → Set X) (inf : ∀ i, (T i).Infinite)
    (sub : ∀ i, ∀ t ∈ T i, A t) (E : Finset X) :
    ∃ U : Set X, U.Infinite ∧ (∀ z ∈ U, B z ∧ ∀ x ∈ E, A x → Red (M.L x z)) ∧
      ∀ i, Set.Infinite {t | t ∈ T i ∧ ∀ z ∈ U, Red (M.L t z)} :=
  localSubsets M r T inf sub E (fun _ x y a b _ ↦ none x y a b)

include none in
theorem linkedOfNoHalf [Nonempty X] : ∃ A, Rich M A ∧ (LinkedCentres M A).Infinite := by
  rcases linkedOrNested M with ⟨A,T,r,sub,inf,w⟩ | done
  · obtain ⟨U,i,a,b⟩ := simultaneousSubsets M none w (fun _ : Unit ↦ {t | T t})
      (fun _ ↦ inf) (fun _ _ h ↦ h) ∅
    obtain ⟨y,uy⟩ := i.nonempty
    have cy : y ∈ Centres M A := ⟨(a y uy).1,fun fin ↦ b ()
      (Set.Finite.subset fin fun t h ↦ ⟨sub t h.1,reverseRed M (h.2 _ uy)⟩)⟩
    refine ⟨A,r,?_⟩
    apply (b ()).mono
    rintro x ⟨tx,h⟩
    exact ⟨⟨sub x tx,fun fin ↦ i (Set.Finite.subset fin fun t ut ↦
      ⟨(a t ut).1,h _ ut⟩)⟩,y,cy,h y uy⟩
  exact done

/-- S is an infinite set of endpoints. The mate of each x in S is
fixed once and for all. On any finite selection, the same infinite set
U completes all edges and both remaining edges admit fixed infinite
sets of pages, uniform over U. -/
def InfiniteAlternatives :=
  ∃ (S : Set X) (mate : X → X), S.Infinite ∧ (∀ x ∈ S, Red (M.L x (mate x))) ∧
    ∀ F : Finset X, ↑F ⊆ S → ∃ U : Set X, U.Infinite ∧ ∀ x ∈ F,
      (∀ z ∈ U, Page M x (mate x) z) ∧
      Set.Infinite {t | t ≠ mate x ∧ ∀ z ∈ U, Page M x z t} ∧
      Set.Infinite {t | t ≠ x ∧ ∀ z ∈ U, Page M (mate x) z t}

/-- All vertices of the half-graph share the same red neighbour. -/
def AnchoredHalf :=
  ∃ p x y a b, HalfGraph M x y a b ∧ ∀ j, Page M (x j) (y j) p

/-- The first chain lives in a fixed rich set with the anchor. The second
chain can be required to see any finite sample of that set in red. -/
def PersistentAt (A : X → Prop) (p : X) :=
  ∀ F : Finset X, ∃ x y a b, HalfGraph M x y a b ∧
    ∀ j, A (x j) ∧ Page M (x j) (y j) p ∧ ∀ t ∈ F, A t → Red (M.L t (y j))

def PersistentHalf := ∃ A p, Rich M A ∧ A p ∧ PersistentAt M A p

theorem PersistentHalf.anchored {M : code.Rep X} (h : PersistentHalf M) : AnchoredHalf M := by
  obtain ⟨_,p,_,_,get⟩ := h
  obtain ⟨x,y,a,b,half,t⟩ := get ∅
  exact ⟨p,x,y,a,b,half,fun j ↦ (t j).2.1⟩

/-- A finite sample of A excludes every candidate with this anchor. -/
theorem persistenceTest (none : ¬ PersistentHalf M) {A : X → Prop} (r : Rich M A)
    {p} (ap : A p) :
    ∃ F : Finset X, ∀ x y a b, HalfGraph M x y a b →
      (∀ j, A (x j) ∧ Page M (x j) (y j) p ∧
        ∀ t ∈ F, A t → Red (M.L t (y j))) → False := by
  by_contra! fail
  exact none ⟨A,p,r,ap,by simpa only [PersistentAt,and_true] using fail⟩

theorem alternativesOfLinked [Nonempty X] (localFree : ¬ PersistentHalf M)
    {A : X → Prop} (r : Rich M A) (i : (LinkedCentres M A).Infinite) :
    InfiniteAlternatives M := by
  classical
  let S := LinkedCentres M A
  choose! mate mateOk using fun x (e : x ∈ S) ↦ e.2
  refine ⟨S,mate,i,fun x m ↦ (mateOk x m).2,fun F sub ↦ ?_⟩
  let E := F ∪ F.image mate
  have inside (p : ↥E) : p.val ∈ Centres M A := by
    obtain ⟨t,m⟩ := p
    rcases Finset.mem_union.mp m with e | e
    · exact (sub e).1
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp e
    exact (mateOk x (sub h)).1
  let T (p : ↥E) := {t | A t ∧ Red (M.L p.val t)}
  have inf (p) : (T p).Infinite := (inside p).2
  have w : RichIn M A (fun _ ↦ True) := by
    intro D
    obtain ⟨z,out,d⟩ := r D
    exact ⟨z,out,trivial,d⟩
  choose test stop using fun p : ↥E ↦ persistenceTest M localFree r (inside p).1
  let G := E ∪ Finset.univ.biUnion test
  obtain ⟨U,u,all,more⟩ := localSubsets M w T inf (fun _ _ h ↦ h.1) G (by
    intro p x y a b hp half
    exact stop p x y a b half fun j ↦ ⟨(hp j).1.1,⟨reverseRed M (hp j).1.2,
      reverseRed M ((hp j).2.2 _ (Finset.mem_union_left _ p.property) (inside p).1)⟩,
      fun t m ↦ (hp j).2.2 t (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,m⟩))⟩)
  have hit (z) (uz : z ∈ U) (p) (ep : p ∈ E) :=
    (all _ uz).2 p (Finset.mem_union_left _ ep) (inside ⟨p,ep⟩).1
  have many (p) (ep : p ∈ E) (q : X) :
      Set.Infinite {t | t ≠ q ∧ ∀ z ∈ U, Page M p z t} := by
    apply ((more ⟨p,ep⟩).sdiff (Set.finite_singleton q)).mono
    exact fun _ h ↦ ⟨h.2,fun z e ↦ ⟨h.1.1.2,reverseRed M (h.1.2 z e)⟩⟩
  refine ⟨U,u,fun x m ↦ ?_⟩
  have ex : x ∈ E := Finset.mem_union_left _ m
  have ey : mate x ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)
  exact ⟨fun z e ↦ ⟨hit z e x ex,hit z e _ ey⟩,many _ ex _,many _ ey _⟩

include none in
theorem infiniteAlternatives [Nonempty X] : InfiniteAlternatives M := by
  obtain ⟨A,r,i⟩ := linkedOfNoHalf M none
  apply alternativesOfLinked M _ r i
  intro h
  obtain ⟨_,x,y,a,b,t,_⟩ := h.anchored
  exact none x y a b t

theorem catalogInfiniteAlternatives {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    (∃ x y a b, HalfGraph R x y a b) ∨ InfiniteAlternatives R := by
  have : Nonempty X := ⟨root⟩
  by_cases h : ∃ x y a b, HalfGraph (sound.repOfNetwork sat) x y a b
  · exact .inl h
  push Not at h
  exact .inr (infiniteAlternatives _ h)

end RACatalog.S0N2.RA79
