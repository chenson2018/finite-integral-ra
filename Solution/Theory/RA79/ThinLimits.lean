/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LimitIsolation

/-! # Disjoint adjacent supports in a finite family of limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B D : X → Prop}

/-- Every infinite set of vertices supplies an exact limiting neighbourhood. -/
theorem fromInfinite (M : code.Rep X) (inf : Set.Infinite {z | D z}) :
    ∃ B, From M B D := by
  classical
  choose z good out using fun F : Finset X ↦ inf.exists_notMem_finset F
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨B,_,e⟩ := cluster (fun F x ↦ Red (M.L x (z F))) U
  refine ⟨B,fun F ↦ ?_⟩
  have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  obtain ⟨G,s,h⟩ := (sub.and (e F)).exists
  exact ⟨_,fun m ↦ out G (s m),good G,h⟩

/-- Keep the full labels on a fixed finite test while improving accuracy
elsewhere. -/
private theorem uniformLabels (a : From M A D) (F : Finset X) :
    ∃ c : ↥F → Fin 5, From M A (fun x ↦ D x ∧ ∀ t : ↥F, M.L t.val x = (c t).val) := by
  classical
  by_contra! bad
  unfold From at bad
  push Not at bad
  choose G fail using bad
  obtain ⟨x,out,d,e⟩ := a (Finset.univ.biUnion G)
  let c (t : ↥F) : Fin 5 := ⟨M.L t.val x,M.lt _ _⟩
  have sub : G c ⊆ Finset.univ.biUnion G := fun _ m ↦
    Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,m⟩
  obtain ⟨t,m,h⟩ := fail c x (fun m ↦ out (sub m)) ⟨d,fun _ ↦ rfl⟩
  have := e t (sub m)
  tauto

private def Clear (M : code.Rep X) (A : X → Prop) (F : Finset X) (z : X) :=
  z ∉ F ∧ ∀ t ∈ F, A t → ¬ Red (M.L t z)

/-- A middle of a red path between equal label vectors misses the test
and avoids all its red contacts. -/
private theorem clearPath {x y z : X} {F : Finset X}
    (p : M.L x z = 1) (q : M.L z y = 1)
    (eq : ∀ t ∈ F, M.L t x = M.L t y)
    (hit : ∀ t ∈ F, A t ↔ Red (M.L t x)) : Clear M A F z := by
  constructor
  · intro m
    have h := eq z m
    rw [rev (.inl rfl) p,q] at h
    contradiction
  intro t m a
  rcases (hit t m).mp a with h|h
  · have s := (eq t m).symm.trans h
    exact sameRed M (.inl s) (s.trans q.symm)
  exact sameRed M (.inr h) (h.trans (rev (.inl rfl) p).symm)

/-- Fix one endpoint and vary the other. Either a middle is in the
support, or infinitely many different middles are available. -/
private theorem splitMiddle (a : From M A D) (F : Finset X) :
    ∃ x ∉ F, D x ∧ (∀ t ∈ F, A t ↔ Red (M.L t x)) ∧
      ((∃ z, Clear M A F z ∧ A z) ∨
        Set.Infinite {z | Clear M A F z ∧ Red (M.L x z)}) := by
  classical
  obtain ⟨x₀,_⟩ := a ∅
  let : Nonempty X := ⟨x₀⟩
  obtain ⟨u,au⟩ := a.limit.both.1
  obtain ⟨c,b⟩ := uniformLabels a (insert u F)
  obtain ⟨x,o,⟨d,r⟩,e⟩ := b (insert u F)
  have hit := fun t (m : t ∈ F) ↦ e t (Finset.mem_insert_of_mem m)
  refine ⟨x,fun m ↦ o (Finset.mem_insert_of_mem m),d,hit,or_iff_not_imp_left.mpr ?_⟩
  intro no fin
  obtain ⟨y,out,⟨_,s⟩,f⟩ := b (insert x fin.toFinset)
  have eq (t) (m : t ∈ insert u F) : M.L t x = M.L t y :=
    (r ⟨t,m⟩).trans (s ⟨t,m⟩).symm
  have m := Finset.mem_insert_self u F
  have nr := comparable M ((e u m).mp au) rfl (eq u m).symm
  obtain ⟨z,p,q⟩ := redPath M (.inl rfl) (show x ≠ y by
    rintro rfl
    exact out (Finset.mem_insert_self _ _)) (fun h ↦ nr (.inl h))
  have clear := clearPath p q (fun t h ↦ eq t (Finset.mem_insert_of_mem h)) hit
  have mem := fin.mem_toFinset.mpr (show Clear M A F z ∧ Red (M.L x z) from ⟨clear,.inl p⟩)
  exact no ⟨z,clear,(f _ (Finset.mem_insert_of_mem mem)).mpr (.inl q)⟩

/-- Every finite test admits a point missing all contacts in the support. -/
theorem Limit.clearPoint (a : Limit M A) (F : Finset X) :
    ∃ z ∉ F, ∀ t ∈ F, A t → ¬ Red (M.L t z) := by
  obtain ⟨_,_,_,_,h⟩ := splitMiddle a.allFrom F
  rcases h with ⟨z,c,_⟩ | inf
  · exact ⟨z,c⟩
  obtain ⟨z,c,_⟩ := inf.nonempty
  exact ⟨z,c⟩

/-- The first alternative needs no finiteness assumption. -/
private theorem clearLimit (p : ∀ F : Finset X, ∃ z, Clear M A F z ∧ A z) :
    ∃ B, From M B A ∧ ∀ t, A t → ¬ B t := by
  classical
  choose z clear a using p
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨B,_,e⟩ := cluster (fun F x ↦ Red (M.L x (z F))) U
  have test (F : Finset X) : ∃ G, F ⊆ G ∧ ∀ x ∈ F, B x ↔ Red (M.L x (z G)) := by
    have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    exact (sub.and (e F)).exists
  refine ⟨B,fun F ↦ ?_,fun t h b ↦ ?_⟩
  · obtain ⟨G,s,g⟩ := test F
    exact ⟨_,fun m ↦ (clear G).1 (s m),a G,g⟩
  obtain ⟨G,s,g⟩ := test {t}
  have m := Finset.mem_singleton_self t
  exact (clear G).2 t (s m) h ((g t m).mp b)

/-- Even allowing half-graphs, there is contact in at least one direction.
The realizations of A can be restricted to any prescribed family D. -/
theorem From.thinAlternative (a : From M A D) (fin : Set.Finite {B | Limit M B}) :
    ∃ B, Limit M B ∧ (∀ t, A t → ¬ B t) ∧
      (From M B A ∨ From M A (fun x ↦ D x ∧ B x)) := by
  classical
  by_cases p : ∀ F : Finset X, ∃ z, Clear M A F z ∧ A z
  · obtain ⟨B,b,dis⟩ := clearLimit p
    exact ⟨B,b.limit,dis,.inl b⟩
  obtain ⟨E,no⟩ := not_forall.mp p
  let I := {B | Limit M B}
  let := fin.fintype
  have fixed : ∃ i : ↥I, ∀ F : Finset X,
      (∀ t ∈ F, A t → ¬ i.val t) ∧
      ∃ x ∉ F, (D x ∧ i.val x) ∧ ∀ t ∈ F, A t ↔ Red (M.L t x) := by
    by_contra bad
    simp only [not_exists,not_forall] at bad
    choose G fail using bad
    let F := E ∪ Finset.univ.biUnion G
    obtain ⟨x,o,d,e,m⟩ := splitMiddle a F
    have inf := m.resolve_left (by
      rintro ⟨z,⟨out,miss⟩,az⟩
      exact no ⟨z,⟨fun h ↦ out (Finset.mem_union_left _ h),
        fun t h ↦ miss t (Finset.mem_union_left _ h)⟩,az⟩)
    obtain ⟨B,b⟩ := fromInfinite M inf
    let i : ↥I := ⟨B,b.limit⟩
    have sub : G i ⊆ F := fun _ h ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
    obtain ⟨z,_,⟨clear,r⟩,f⟩ := b (insert x F)
    exact fail i ⟨fun t h at' bt ↦ clear.2 t (sub h) at'
      ((f t (Finset.mem_insert_of_mem (sub h))).mp bt),x,fun h ↦ o (sub h),
      ⟨d,(f x (Finset.mem_insert_self _ _)).mpr r⟩,fun t h ↦ e t (sub h)⟩
  obtain ⟨i,test⟩ := fixed
  exact ⟨_,i.property,fun t ↦ (test {t}).1 t (Finset.mem_singleton_self _),
    .inr fun F ↦ (test F).2⟩

/-- Without half-graphs every support has a neighbour disjoint from it
on the entire base, including exceptional vertices. -/
theorem Limit.thinContact (a : Limit M A) (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {B | Limit M B}) :
    ∃ B, Limit M B ∧ (∀ t, A t → ¬ B t) ∧ From M A B ∧ From M B A := by
  obtain ⟨B,b,dis,h⟩ := a.allFrom.thinAlternative fin
  have ba : From M B A := h.elim id fun k ↦
    (k.reciprocal free (fun _ t ↦ t.2)).fromLimit b
  exact ⟨B,b,dis,(contact free a b).mpr ba,ba⟩

/-- Two neighbours of the same limit intersect. -/
theorem From.overlap (a : From M A B) (b : From M A D) (d : Limit M D)
    (free : ∀ x y c e, ¬ HalfGraph M x y c e) : ∃ t, B t ∧ D t := by
  obtain ⟨F,test⟩ := ((contact free b.limit d).mp b).reciprocal free (fun _ h ↦ h)
  obtain ⟨x,o,u,e⟩ := a F
  exact ⟨x,u,test x o e⟩

/-- In a clique of at least three limits, the disjoint neighbours are
pairwise distinct and outside the clique. -/
theorem thinNeighbours {ι : Type*} (P : ι → X → Prop)
    (many : ∀ i j : ι, ∃ k, k ≠ i ∧ k ≠ j)
    (adj : ∀ i j, i ≠ j → From M (P i) (P j))
    (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {B | Limit M B}) :
    ∃ Q : ι → X → Prop, Function.Injective Q ∧
      (∀ i j, Q i ≠ P j) ∧
      ∀ i, From M (P i) (Q i) ∧ From M (Q i) (P i) ∧ ∀ t, P i t → ¬ Q i t := by
  have lim (i) : Limit M (P i) := by
    obtain ⟨k,h,_⟩ := many i i
    exact (adj _ _ h.symm).limit
  choose Q q dis left right using fun i ↦ (lim i).thinContact free fin
  refine ⟨Q,?_,?_,fun i ↦ ⟨left i,right i,dis i⟩⟩
  · intro i j eq
    by_contra ne
    obtain ⟨t,h,r⟩ := (adj j i (Ne.symm ne)).overlap (left j) (q j) free
    exact dis i t h (eq.symm ▸ r)
  intro i j eq
  obtain ⟨k,h,g⟩ := many i j
  obtain ⟨t,u,v⟩ := (adj k i h).overlap (adj k j g) (lim j) free
  exact dis i t u (eq.symm ▸ v)

end RACatalog.S0N2.RA79.PageCover
