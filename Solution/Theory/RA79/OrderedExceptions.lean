/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MiddleAccumulation
public import Solution.Theory.RA79.InfiniteColumns

/-! # Interleaved families of actual return middles at exceptional anchors -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop} {b : ℕ} {h u v : X}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

/-- One actual middle in the exclusive part of B, tested on E. -/
def BetweenEnds (M : code.Rep X) (b : ℕ) (A B C : X → Prop)
    (E : Finset X) (h v w : X) :=
  B w ∧ ¬ A w ∧ ¬ C w ∧ M.L v w = 1 ∧ M.L h w = b ∧
    ∃ l, Red (M.L h l) ∧ M.L w l = b ∧ ∀ t ∈ E,
      (A t ↔ Red (M.L t l)) ∧ (Red (M.L t l) ∨ M.L t l = 7 - b)

include free in
private theorem ExceptionAt.later (e : ExceptionAt M b A B C h D) (blue : Blue b)
    (a : Limit M A) (s : Limit M B) (c : Limit M C)
    (du : D u) (dv : D v) (uv : M.L u v = 1) (E F : Finset X) :
    ∃ w ∉ F, BetweenEnds M b A B C E h v w ∧ (∀ t ∈ F, D t ↔ Red (M.L t w)) ∧
      ∀ t ∈ F, ¬ A t → M.L v t = 1 → M.L w t = b := by
  classical
  have d := e.anchor.limit
  obtain ⟨G,g⟩ := d.contactTest free a
  obtain ⟨H,k⟩ := d.contactTest free s
  obtain ⟨I,q⟩ := d.contactTest free c
  let L := insert u (insert v (G ∪ H ∪ I ∪ E ∪ F))
  obtain ⟨l,w,o,r,up,down,t⟩ := e.anchor L
  have mw := (redTriangle M uv ((t u (by simp [L])).2.2.mp du)
    ((t v (by simp [L])).2.2.mp dv)).1
  have aw := mt (g w (fun m ↦ o (by simp [L,m]))
    (fun x m ↦ (t x (by simp [L,m])).2.2)).mp e.misses
  have bw := (k w (fun m ↦ o (by simp [L,m]))
    (fun x m ↦ (t x (by simp [L,m])).2.2)).mpr e.sees
  have cw := mt (q w (fun m ↦ o (by simp [L,m]))
    (fun x m ↦ (t x (by simp [L,m])).2.2)).mp e.separate
  refine ⟨w,fun m ↦ o (by simp [L,m]),⟨bw,aw,cw,mw,up,l,r,down,fun x m ↦
    ⟨(t x (by simp [L,m])).1,(t x (by simp [L,m])).2.1⟩⟩,
    fun x m ↦ (t x (by simp [L,m])).2.2,fun x m n eq ↦ ?_⟩
  obtain ⟨z,y,_⟩ := t x (by simp [L,m])
  have lx := (flip M (br blue) (y.resolve_left (mt z.mpr n))).trans (bd blue)
  exact step M blue down lx (comparable M (.inl rfl) mw eq)

include free in
/-- For b = 3 the anchors are high over E. Each has infinitely many
return middles above it, red to every other anchor. The middles are
all blue to each other and descend strictly from stage to stage. -/
theorem Accumulation.tracked (p : Accumulation M b A B C) (blue : Blue b)
    (a : Limit M A) (s : Limit M B) (E : Finset X) :
    ∃ (x : ℕ → X) (y : ℕ → ℕ → X) (v : X) (D : ℕ → X → Prop), BlueChain M x ∧
      (∀ i, A (x i) ∧ C (x i) ∧ ¬ B (x i) ∧ x i ∉ E ∧ ∀ t ∈ E,
        (B t ↔ Red (M.L t (x i))) ∧ (Red (M.L t (x i)) ∨ M.L t (x i) = b)) ∧
      (∀ i, ExceptionAt M b A B C (x i) (D i) ∧ ∀ t ∈ E, C t ↔ D i t) ∧
      (∀ i j, D i (x j) ↔ i ≠ j) ∧
      (∀ i n, BetweenEnds M b A B C E (x i) v (y i n) ∧ y i n ∉ E ∧
        ∀ t ∈ E, C t ↔ Red (M.L t (y i n))) ∧
      (∀ i j n, Red (M.L (x j) (y i n)) ↔ i ≠ j) ∧
      ∀ i n j m, i+n < j+m → M.L (y j m) (y i n) = b := by
  classical
  have edge : ∃ u v, C u ∧ C v ∧ M.L u v = 1 := by
    rcases blue with rfl|rfl
    · exact middleEdge p.via.low
    exact middleEdge p.via.high
  obtain ⟨u,v,cu,cv,uv⟩ := edge
  obtain ⟨x,P,bx,d,r⟩ := p.array free (insert u (insert v E))
  let S (i : ℕ) := {w | BetweenEnds M b A B C E (x i) v w ∧ w ∉ E ∧ ∀ t ∈ E, C t ↔ Red (M.L t w)}
  let R (t w : X) := M.L w t = b
  have family (i) (F : Finset X) : ∃ w ∉ F, w ∈ S i ∧
      (∀ t ∈ F, P i t ↔ Red (M.L t w)) ∧ ∀ t ∈ F, (∃ j, t ∈ S j) → R t w := by
    have pu := ((d i).2.2 u (by simp)).2.2.mp cu
    have pv := ((d i).2.2 v (by simp)).2.2.mp cv
    obtain ⟨w,o,h,l,z⟩ := (d i).1.later free blue a s p.via.limit pu pv uv E (E ∪ F)
    have hit (t) (m : t ∈ E) : C t ↔ Red (M.L t w) :=
      ((d i).2.2 t (by simp [m])).2.2.trans (l _ (Finset.mem_union_left _ m))
    refine ⟨w,fun m ↦ o (by simp [m]),⟨h,fun m ↦ o (by simp [m]),hit⟩,
      fun t m ↦ l t (Finset.mem_union_right _ m),fun t m g ↦ ?_⟩
    obtain ⟨j,tj⟩ := g
    exact z t (Finset.mem_union_right _ m) tj.1.2.1 tj.1.2.2.2.1
  obtain ⟨g,y,inc,_,table,good,ord⟩ := simultaneousOrdered free bx (S := S) R family
    (b := False) (fun i j ↦ by simpa using r i j)
  obtain ⟨c,k,lab⟩ := bx
  refine ⟨x ∘ g,y,v,P ∘ g,⟨c,k,fun _ _ h ↦ lab _ _ (inc h)⟩,fun i ↦ ?_,
    fun i ↦ ⟨(d (g i)).1,fun t m ↦ ((d (g i)).2.2 t (by simp [m])).2.2⟩,
    fun i j ↦ (r _ _).trans inc.injective.ne_iff,good,
    fun i j n ↦ ?_,ord⟩
  · obtain ⟨e,o,z⟩ := d (g i)
    obtain ⟨u',w,t⟩ := e.inside
    exact ⟨u',w,t,fun m ↦ o (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)),fun l m ↦
      ⟨(z l (by simp [m])).1,(z l (by simp [m])).2.1⟩⟩
  exact (table i j n).trans (by simp)

include free in
/-- For b = 3 the anchors are high over E. Each has infinitely many
return middles above it, red to every other anchor. The middles are
all blue to each other and descend strictly from stage to stage. -/
theorem Accumulation.ordered (p : Accumulation M b A B C) (blue : Blue b)
    (a : Limit M A) (s : Limit M B) (E : Finset X) :
    ∃ (x : ℕ → X) (y : ℕ → ℕ → X) (v : X), BlueChain M x ∧
      (∀ i, A (x i) ∧ C (x i) ∧ ¬ B (x i) ∧ x i ∉ E ∧ ∀ t ∈ E,
        (B t ↔ Red (M.L t (x i))) ∧ (Red (M.L t (x i)) ∨ M.L t (x i) = b)) ∧
      (∀ i n, BetweenEnds M b A B C E (x i) v (y i n)) ∧
      (∀ i j n, Red (M.L (x j) (y i n)) ↔ i ≠ j) ∧
      ∀ i n j m, i+n < j+m → M.L (y j m) (y i n) = b := by
  obtain ⟨x,y,v,_,chain,h,_,_,t,r,z⟩ := p.tracked free blue a s E
  exact ⟨x,y,v,chain,h,fun i n ↦ (t i n).1,r,z⟩

end RACatalog.S0N2.RA79.PageCover
