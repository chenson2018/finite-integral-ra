/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointRoots
public import Solution.Theory.RA79.RootTriangle

/-! # Unboundedly many gaps outside any finite set -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalEdge
variable {X : Type*} {M : code.Rep X} {d : ℕ}

/-- The order of selection is C, B, A. Each point must avoid the gaps of
all earlier candidates, but only the chosen points constrain later choices. -/
theorem tripartiteGaps (r : Red d) (A B C : Finset X)
    (ab : ∀ x ∈ A, ∀ y ∈ B, M.L x y = d)
    (bc : ∀ y ∈ B, ∀ z ∈ C, M.L y z = d)
    (ca : ∀ z ∈ C, ∀ x ∈ A, M.L z x = d)
    (n : ℕ) (a : 2 * n < A.card) (b : A.card * n + n < B.card)
    (c : (A.card + B.card) * n < C.card) :
    ∃ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C) ∧
      ∃ s : Finset X, (↑s : Set X) ⊆ Gaps M x ∧ s.card = n := by
  classical
  let U := A ∪ B ∪ C
  by_contra! bad
  have small (x) (h : x ∈ U) : ∃ G : Finset X, Gaps M x = ↑G ∧ G.card ≤ n := by
    have no := bad x (by simpa [U,or_assoc] using h)
    have f : (Gaps M x).Finite := by
      by_contra e
      obtain ⟨s,u,l⟩ := Set.Infinite.exists_subset_card_eq e n
      exact no s u l
    refine ⟨f.toFinset,f.coe_toFinset.symm,?_⟩
    by_contra! e
    obtain ⟨s,u,l⟩ := Finset.exists_subset_card_eq e.le
    exact no s (fun _ m ↦ f.mem_toFinset.mp (u m)) l
  have bound (x) : ∃ G : Finset X, (x ∈ U → Gaps M x = ↑G) ∧ G.card ≤ n := by
    by_cases h : x ∈ U
    · obtain ⟨G,g,l⟩ := small x h
      exact ⟨G,fun _ ↦ g,l⟩
    exact ⟨∅,fun m ↦ (h m).elim,by simp⟩
  choose G g l using bound
  have size (S : Finset X) := Finset.card_biUnion_le_card_mul S G n (fun x _ ↦ l x)
  obtain ⟨z,hz,nz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (((size (A ∪ B)).trans (Nat.mul_le_mul_right n (Finset.card_union_le A B))).trans_lt c)
  obtain ⟨y,hy,ny⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (((Finset.card_union_le (A.biUnion G) (G z)).trans (Nat.add_le_add (size A) (l z))).trans_lt b)
  obtain ⟨x,hx,nx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (((Finset.card_union_le (G y) (G z)).trans (Nat.add_le_add (l y) (l z))).trans_lt
      (show n + n < A.card by omega))
  have gx := g x (by simp [U,hx])
  have gy := g y (by simp [U,hy])
  have gz := g z (by simp [U,hz])
  apply triangleFinite (x := x) (p := y) (y := z) (M := M) _ _ _ _ _ _ _ _ _
    r (rev r (ca _ hz _ hx)) (ab _ hx _ hy) (bc _ hy _ hz)
  · rw [gx]; exact (G x).finite_toSet
  · rw [gz]; exact (G z).finite_toSet
  · rw [gy]; exact (G y).finite_toSet
  · rw [gx]; exact fun h ↦ nz (Finset.mem_biUnion.mpr ⟨x,Finset.mem_union_left _ hx,h⟩)
  · rw [gx]; exact fun h ↦ ny (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x,hx,h⟩))
  · rw [gz]; exact fun h ↦ nx (Finset.mem_union_right _ h)
  · rw [gz]; exact fun h ↦ ny (Finset.mem_union_right _ h)
  · rw [gy]; exact fun h ↦ nx (Finset.mem_union_left _ h)
  · rw [gy]; exact fun h ↦ nz (Finset.mem_biUnion.mpr ⟨y,Finset.mem_union_right _ hy,h⟩)

/-- In a complete cyclic tripartite graph, one part has only countably
many vertices with finitely many gaps. If the second and third parts
both have uncountably many, the first has only finitely many. -/
theorem tripartiteCountable (r : Red d) (A B C : Set X)
    (ab : ∀ x ∈ A, ∀ y ∈ B, M.L x y = d)
    (bc : ∀ y ∈ B, ∀ z ∈ C, M.L y z = d)
    (ca : ∀ z ∈ C, ∀ x ∈ A, M.L z x = d) :
    {x ∈ A | (Gaps M x).Finite}.Finite ∨ {x ∈ B | (Gaps M x).Finite}.Countable ∨
      {x ∈ C | (Gaps M x).Finite}.Countable := by
  classical
  by_contra! h
  obtain ⟨a,b,c⟩ := h
  have seq (S : Set X) (e : S.Infinite) :
      ∃ T : Set X, T ⊆ S ∧ T.Countable ∧ T.Infinite := by
    let f := Set.Infinite.natEmbedding S e
    let g : ℕ → X := fun i ↦ (f i).val
    exact ⟨Set.range g,by rintro _ ⟨i,rfl⟩; exact (f i).property,Set.countable_range g,
      Set.infinite_range_of_injective (fun _ _ h ↦ f.injective (Subtype.ext h))⟩
  obtain ⟨P,subP,cp,ip⟩ := seq _ a
  let : Countable ↥P := cp
  have gp := Set.countable_iUnion (fun i : ↥P ↦ (subP i.property).2.countable)
  have rich : ({x ∈ B | (Gaps M x).Finite} \ ⋃ i : ↥P, Gaps M i.val).Infinite := by
    intro fin
    apply b
    exact (fin.countable.union gp).mono fun x h ↦ by
      by_cases t : x ∈ ⋃ i : ↥P, Gaps M i.val
      · exact .inr t
      exact .inl ⟨h,t⟩
  obtain ⟨Q,subQ,cq,iq⟩ := seq _ rich
  let : Countable ↥Q := cq
  have gq := Set.countable_iUnion (fun i : ↥Q ↦ (subQ i.property).1.2.countable)
  obtain ⟨z,⟨hz,fz⟩,nz⟩ := Set.not_subset.mp (mt (gp.union gq).mono c)
  obtain ⟨y,hy,zy⟩ := (iq.sdiff fz).nonempty
  obtain ⟨⟨by',fy⟩,py⟩ := subQ hy
  obtain ⟨x,hx,nx⟩ := (ip.sdiff (fy.union fz)).nonempty
  obtain ⟨ax,fx⟩ := subP hx
  exact triangleFinite fx fz fy
    (fun t ↦ nz (.inl (Set.mem_iUnion.mpr ⟨⟨x,hx⟩,t⟩)))
    (fun t ↦ py (Set.mem_iUnion.mpr ⟨⟨x,hx⟩,t⟩))
    (fun t ↦ nx (.inr t)) zy (fun t ↦ nx (.inl t))
    (fun t ↦ nz (.inr (Set.mem_iUnion.mpr ⟨⟨y,hy⟩,t⟩)))
    r (rev r (ca z hz x ax)) (ab x ax y by') (bc y by' z hz)

private theorem blueBlock (F : Finset X) {n : ℕ} (x : Fin (n + F.card) → X)
    {k : ℕ} (b : Blue k) (h : ∀ i j, i < j → M.L (x i) (x j) = k) :
    ∃ A : Finset X, A.card = n ∧ ∀ t ∈ A, t ∉ F ∧ ∃ i, x i = t := by
  classical
  have ne (i j) (l : i < j) : x i ≠ x j := by
    intro e
    have := h i j l
    rw [e,M.L_self] at this
    unfold Blue at b
    omega
  have inj : Function.Injective x := fun i j e ↦
    le_antisymm (le_of_not_gt fun l ↦ ne _ _ l e.symm) (le_of_not_gt fun l ↦ ne _ _ l e)
  have count := Finset.le_card_sdiff F (Finset.univ.image x)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at count
  obtain ⟨A,u,l⟩ := Finset.exists_subset_card_eq (show n ≤ _ from
    (show n ≤ n + F.card - F.card by omega).trans count)
  refine ⟨A,l,fun t ht ↦ ?_⟩
  obtain ⟨m,o⟩ := Finset.mem_sdiff.mp (u ht)
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp m
  exact ⟨o,i,e⟩

/-- Infinitely many roots have at least n distinct exceptional red neighbours. -/
theorem manyGaps [Nonempty X] (M : code.Rep X) (n : ℕ) :
    Set.Infinite {x | ∃ s : Finset X, (↑s : Set X) ⊆ Gaps M x ∧ s.card = n} := by
  classical
  intro small
  let F := small.toFinset
  let a := 2 * n + 1
  let b := a * n + n + 1
  let c := (a + b) * n + 1
  let N := a + b + c + 3 * F.card
  obtain ⟨p,x,y,r,k,l,m,o⟩ := finiteJoint M N
  let i (t : Fin (a + F.card)) : Fin N := ⟨t.val,by unfold N; omega⟩
  let j (t : Fin (b + F.card)) : Fin N := ⟨t.val,by unfold N; omega⟩
  let h (t : Fin (c + F.card)) : Fin N := ⟨b + F.card + t.val,by unfold N; omega⟩
  obtain ⟨A,ca,ma⟩ := blueBlock F (p ∘ i) (.inl rfl)
    (fun _ _ lt ↦ o.order _ _ lt)
  obtain ⟨B,cb,mb⟩ := blueBlock F (x ∘ j) o.first
    (fun _ _ lt ↦ (o.chains _ _ lt).1)
  obtain ⟨C,cc,mc⟩ := blueBlock F (y ∘ h) o.second
    (fun s t lt ↦ (o.chains (h s) (h t) (Nat.add_lt_add_left lt _)).2)
  have ab : ∀ u ∈ A, ∀ v ∈ B, M.L u v = r := by
    intro u g v e
    obtain ⟨t,rfl⟩ := (ma u g).2
    obtain ⟨s,rfl⟩ := (mb v e).2
    exact (o.anchors _ _).1
  have bc : ∀ u ∈ B, ∀ v ∈ C, M.L u v = r := by
    intro u g v e
    obtain ⟨t,rfl⟩ := (mb u g).2
    obtain ⟨s,rfl⟩ := (mc v e).2
    exact o.early (j t) (h s) (show t.val ≤ b + F.card + s.val by omega)
  have ca' : ∀ u ∈ C, ∀ v ∈ A, M.L u v = r := by
    intro u g v e
    obtain ⟨t,rfl⟩ := (mc u g).2
    obtain ⟨s,rfl⟩ := (ma v e).2
    exact (o.anchors _ _).2
  obtain ⟨u,g,e⟩ := tripartiteGaps o.red A B C ab bc ca' n
    (by rw [ca]; exact Nat.lt_succ_self _) (by rw [ca,cb]; exact Nat.lt_succ_self _)
    (by rw [ca,cb,cc]; exact Nat.lt_succ_self _)
  have mem : u ∈ F := small.mem_toFinset.mpr e
  exact g.elim (fun t ↦ (ma _ t).1 mem)
    (fun h ↦ h.elim (fun t ↦ (mb _ t).1 mem) (fun t ↦ (mc _ t).1 mem))

end RACatalog.S0N2.RA79
