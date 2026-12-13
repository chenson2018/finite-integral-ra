/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootHalf

/-!
# Common completions at roots without gaps

When the blue contacts are convex in both signed orders, every point
in either order is red to exactly one end of the other order. Red edges
join opposite types. A return from a high point to a low point gives
simultaneous common completions for every finite sample of one type
of edge.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts
namespace IntervalEdge

variable {X : Type*} {M : code.Rep X} {x y p q : X} {b d : ℕ}

theorem farContact (r : Red d) (k : Blue b) (t : Tail M x d y b)
    (F : Finset X) : ∃ p, M.L x p = d ∧ Extreme M F b p ∧ Red (M.L y p) := by
  classical
  obtain ⟨u,i,g⟩ := t
  obtain ⟨p,j,h⟩ := extreme M r k x (insert u F)
  exact ⟨p,j,fun z m ↦ h _ (Finset.mem_insert_of_mem m),
    g p j ((h u (by simp)).resolve_left (comparable M r i j))⟩

theorem uniqueEnd (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (t : Tail M x d y b) (u : Tail M x d y (7 - b)) : False := by
  classical
  obtain ⟨z,i,yz⟩ := bracket M r k (oppositeOutside r a).1
  obtain ⟨p,j,h,l⟩ := farContact r k t {z}
  obtain ⟨q,m,g,n⟩ := farContact r (br k) u {z}
  have zp := (h z (by simp)).resolve_left (comparable M r i j)
  have qz := (flip M (br k) ((g z (by simp)).resolve_left (comparable M r i m))).trans (bd k)
  exact ray f r k a m n i (fun red ↦ rb red k yz) j qz zp l

/-- Passing along a red edge exchanges the two ends. -/
theorem otherEnd (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (i : M.L x p = d) (h : Red (M.L y p)) (t : Tail M x d y b) :
    Tail M x (3 - d) p (7 - b) := by
  obtain ⟨j,l,s⟩ := chooseSide r a i h
  have ne : j ≠ b := by
    rintro rfl
    obtain ⟨u,m,pu,n⟩ := s
    exact uniqueEnd f r l a t (tailOf r (br l) (oppositeOutside r a) (f r a)
      i h m (flip M l pu) n)
  have eq : j = 7 - b := by unfold Blue at *; omega
  subst j
  obtain ⟨q,m,yq,n⟩ := across f r (br k) a i h s
  rw [bd k] at yq
  have e := i.trans (rd r).symm
  exact tailOf (rr r) (br k) (oppositeOutside (rr r) e) (f (rr r) e)
    a (reverseRed M h) m (flip M k yq) n

theorem sameEnd (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (i : M.L x p = d) (t : Tail M x d y b) (u : Tail M x (3 - d) p b) :
    ¬ Red (M.L y p) :=
  fun h ↦ uniqueEnd f (rr r) k (i.trans (rd r).symm) u (otherEnd f r k a i h t)

theorem farPair (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (t : Tail M x d y b) (F : Finset X) :
    ∃ q c, M.L x q = 3 - d ∧ M.L x c = d ∧ Extreme M F (7 - b) q ∧
      Extreme M F b c ∧ Tail M x d q b ∧ Tail M x (3 - d) c (7 - b) ∧ Red (M.L q c) := by
  obtain ⟨p,i,_,h⟩ := farContact r k t ∅
  have u := otherEnd f r k a i h t
  obtain ⟨q,j,l,n⟩ := farContact (rr r) (br k) u F
  have w := otherEnd f (rr r) (br k) (i.trans (rd r).symm) j n u
  rw [rd r,bd k] at w
  obtain ⟨c,m,g,o⟩ := farContact r k w F
  exact ⟨q,c,j,m,l,g,w,otherEnd f r k j m o w,o⟩

theorem hasEnd (f : Flat M x) (r : Red d) (k : Blue b) :
    ∃ y, M.L x y = 3 - d ∧ Tail M x d y b := by
  obtain ⟨y,a,n⟩ := escapeTail M x r (br k)
  obtain ⟨j,l,t⟩ := someTail r (oppositeOutside r a) (f r a)
  have ne : j ≠ 7 - b := fun e ↦ n (e ▸ t)
  exact ⟨y,a, (show j = b by unfold Blue at *; omega) ▸ t⟩

/-- Edges with the second endpoint red to the initial segment of the
first order, in direction b. -/
def Family (M : code.Rep X) (x : X) (d b : ℕ) (e : X × X) :=
  M.L x e.1 = d ∧ M.L x e.2 = 3 - d ∧ Red (M.L e.2 e.1) ∧ Tail M x d e.2 (7 - b)

/-- The two families cover all red edges between the two orders. -/
theorem classify (f : Flat M x) (r : Red d) (i : M.L x p = d) (a : M.L x y = 3 - d)
    (h : Red (M.L y p)) : ∃ b, Blue b ∧ Family M x d b (p,y) := by
  obtain ⟨j,l,t⟩ := someTail r (oppositeOutside r a) (f r a)
  exact ⟨7-j,br l,i,a,h,by rw [bd l]; exact t⟩

/-- Every finite sample from either family admits infinitely many simultaneous pages.
The new pages are blue to the original root. -/
theorem commonPages (f : Flat M x) (r : Red d) (k : Blue b) (F : Finset (X × X))
    (sub : ∀ e ∈ F, Family M x d b e) :
    Set.Infinite {w | Blue (M.L x w) ∧ ∀ e ∈ F, Page M e.1 e.2 w} := by
  classical
  obtain ⟨y,a,t⟩ := hasEnd f r k
  obtain ⟨z,j,u⟩ := hasEnd f r (br k)
  obtain ⟨p,i,_,h⟩ := farContact r (br k) u ∅
  intro small
  let G := insert (p,z) F
  let E := small.toFinset ∪ G.image Prod.fst ∪ G.image Prod.snd
  obtain ⟨q,c,l,m,lo,hi,v,s,o⟩ := farPair f r k a t E
  obtain ⟨w,cw,wq⟩ := middle M k (reverseRed M o)
  have page (e : X × X) (g : e ∈ G) : Page M e.1 e.2 w := by
    have fam : Family M x d b e := by
      rcases Finset.mem_insert.mp g with rfl|mem
      · exact ⟨i,j,h,u⟩
      exact sub _ mem
    obtain ⟨i',j',h',t'⟩ := fam
    have m₁ : e.1 ∈ E := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem Prod.fst g))
    have m₂ : e.2 ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd g)
    have a' := otherEnd f r (br k) j' i' h' t'
    rw [bd k] at a'
    have low (v : X) (e : v ∈ E) (n : ¬ Red (M.L q v)) : M.L q v = b :=
      (flip M (br k) ((lo v e).resolve_left (fun red ↦ n (reverseRed M red)))).trans (bd k)
    exact ⟨diagonal M k ((hi e.1 m₁).resolve_left (comparable M r i' m)) cw wq
      (low _ m₁ (sameEnd f r k l i' v a')),
      diagonal M k ((hi e.2 m₂).resolve_left (sameEnd f r (br k) j' m t' s)) cw wq
        (low _ m₂ (comparable M (rr r) l j'))⟩
  have edge : Page M p z w := page _ (Finset.mem_insert_self _ _)
  have pw := (cyc r i (show Red (M.L x z) from j.symm ▸ rr r) (reverseRed M h)).2
  have eq := (cyc r pw edge.1 edge.2).1
  have nr := comparable M (rr r) (rev r i) eq
  have ne : x ≠ w := by
    intro e
    rw [← e,rev r m] at cw
    exact rb (rr r) k cw
  have nz := mt (M.eq_zero_iff x w).mp ne
  have lt : M.L x w < 5 := M.lt x w
  have blue : Blue (M.L x w) := by unfold Blue Red at *; omega
  have mem : w ∈ E := Finset.mem_union_left _ (Finset.mem_union_left _
    (small.mem_toFinset.mpr ⟨blue,fun e g ↦ page _ (Finset.mem_insert_of_mem g)⟩))
  have bad := hi _ mem
  rw [flip M k cw] at bad
  unfold Blue Red at *
  omega

theorem outward (f : Flat M x) (r : Red d) (k : Blue b) (a : M.L x y = 3 - d)
    (t : Tail M x d y b) (i : M.L x p = d) (h : Red (M.L y p)) (j : M.L x q = d)
    (pq : M.L p q = b) : Red (M.L y q) := by
  by_contra n
  exact uniqueEnd f r k a t (tailOf r (br k) (oppositeOutside r a) (f r a)
    i h j (flip M k pq) n)

/-- An infinite rectangle with the prescribed corner. Both chains move
outwards, so all four edges are present for each pair of indices. -/
theorem expand (f : Flat M x) (r : Red d) (k : Blue b) (seed : Family M x d b (p, y)) :
    ∃ P Q : ℕ → X, P 0 = p ∧ Q 0 = y ∧
      (∀ i j, i < j → M.L (P i) (P j) = 7 - b ∧ M.L (Q i) (Q j) = b) ∧
      ∀ i j, Family M x d b (P i,Q j) := by
  classical
  let rel (u v : X × X) := M.L u.1 v.1 = 7 - b ∧ M.L u.2 v.2 = b
  let good (u : X × X) := Family M x d b u ∧ rel (p,y) u
  have more (F : Finset (X × X)) (sub : ∀ e ∈ F, good e) :
      ∃ e, good e ∧ ∀ u ∈ F, rel u e := by
    let G := insert (p,y) F
    let E := G.image Prod.fst ∪ G.image Prod.snd
    obtain ⟨q,c,l,m,lo,hi,v,_,o⟩ := farPair f r (br k) seed.2.1 seed.2.2.2 E
    rw [bd k] at lo
    have all (u : X × X) (g : u ∈ G) : rel u (c,q) := by
      have fam : Family M x d b u := by
        rcases Finset.mem_insert.mp g with rfl|mem
        · exact seed
        exact (sub _ mem).1
      exact ⟨(hi _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst g))).resolve_left
        (comparable M r fam.1 m),
        (lo _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd g))).resolve_left
          (comparable M (rr r) fam.2.1 l)⟩
    exact ⟨(c,q),⟨⟨m,l,o,v⟩,all _ (Finset.mem_insert_self _ _)⟩,
      fun u h ↦ all _ (Finset.mem_insert_of_mem h)⟩
  obtain ⟨e,g,a⟩ := exists_seq_of_forall_finset_exists good rel more
  let z : ℕ → X × X := fun i ↦ Nat.casesOn i (p,y) e
  have diag (i) : Family M x d b (z i) := by
    cases i with
    | zero => exact seed
    | succ n => exact (g n).1
  have step' (i j) (lt : i < j) : rel (z i) (z j) := by
    cases j with
    | zero => omega
    | succ m =>
      cases i with
      | zero => exact (g m).2
      | succ n => exact a n m (by omega)
  refine ⟨fun i ↦ (z i).1,fun i ↦ (z i).2,rfl,rfl,step',fun i j ↦ ?_⟩
  obtain ⟨u,v,h,t⟩ := diag i
  obtain ⟨u',v',h',t'⟩ := diag j
  refine ⟨u,v',?_,t'⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · have w := otherEnd f r (br k) v u h t
    rw [bd k] at w
    exact reverseRed M (outward f (rr r) k (u.trans (rd r).symm) w v
      (reverseRed M h) v' (step' i j lt).2)
  · subst j
    exact h
  exact outward f r (br k) v' t' u' h' u (step' j i lt).1

/-- The two chains start at the specified corners. Every finite square
of the rectangle has infinitely many common pages outside the two orders. -/
def RootRectangle (M : code.Rep X) (x p y : X) (d : ℕ) :=
  ∃ (P Q : ℕ → X) (b : ℕ), Blue b ∧ P 0 = p ∧ Q 0 = y ∧
    (∀ i j, i < j → M.L (P i) (P j) = 7 - b ∧ M.L (Q i) (Q j) = b) ∧
    (∀ i j, M.L x (P i) = d ∧ M.L (P i) (Q j) = d ∧ M.L (Q j) x = d) ∧
    ∀ F : Finset ℕ, Set.Infinite {w | Blue (M.L x w) ∧ ∀ i ∈ F, ∀ j ∈ F, Page M (P i) (Q j) w}

theorem rectangle (f : Flat M x) (r : Red d) (i : M.L x p = d) (a : M.L x y = 3 - d)
    (h : Red (M.L y p)) : RootRectangle M x p y d := by
  classical
  obtain ⟨b,k,s⟩ := classify f r i a h
  obtain ⟨P,Q,l,m,g,c⟩ := expand f r k s
  refine ⟨P,Q,b,k,l,m,g,fun u v ↦ ?_,fun F ↦ ?_⟩
  · obtain ⟨ip,aq,z,_⟩ := c u v
    exact ⟨ip,(cyc r ip (show Red (M.L x (Q v)) from aq.symm ▸ rr r)
      (reverseRed M z)).2,(rev (rr r) aq).trans (rd r)⟩
  let G := (F ×ˢ F).image (fun e ↦ (P e.1,Q e.2))
  have sub (e) (u : e ∈ G) : Family M x d b e := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp u
    exact c _ _
  apply (commonPages f r k G sub).mono
  exact fun w u ↦ ⟨u.1,fun i t j v ↦ u.2 _ (Finset.mem_image_of_mem _
    (Finset.mem_product.mpr ⟨t,v⟩ : (i,j) ∈ F ×ˢ F))⟩

theorem RootRectangle.pages (s : RootRectangle M x p y d) (r : Red d) :
    Set.Infinite {z | Page M x p z} ∧ Set.Infinite {z | Page M x y z} ∧
    Set.Infinite {z | Page M p y z} := by
  obtain ⟨P,Q,b,k,rfl,rfl,g,c,u⟩ := s
  have inj (V : ℕ → X) (v : ∀ i j, i < j → V i ≠ V j) : Function.Injective V := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (v _ _ h e).elim
    · exact h
    exact (v _ _ h e.symm).elim
  have pair (i j) (h : i < j) : P i ≠ P j ∧ Q i ≠ Q j := by
    obtain ⟨l,m⟩ := g i j h
    constructor
    · intro e
      rw [e,M.L_self] at l
      unfold Blue at k
      omega
    intro e
    rw [e,M.L_self] at m
    unfold Blue at k
    omega
  refine ⟨(Set.infinite_range_of_injective (inj Q fun i j h ↦ (pair i j h).2)).mono ?_,
    (Set.infinite_range_of_injective (inj P fun i j h ↦ (pair i j h).1)).mono ?_,
    (u {0}).mono ?_⟩
  · rintro _ ⟨j,rfl⟩
    obtain ⟨_,m,n⟩ := c 0 j
    exact ⟨reverseRed M (n.symm ▸ r),m.symm ▸ r⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨l,m,_⟩ := c i 0
    exact ⟨l.symm ▸ r,reverseRed M (m.symm ▸ r)⟩
  exact fun z hz ↦ hz.2 0 (by simp) 0 (by simp)

/-- All the red entries of an aligned half-graph are in one family. -/
theorem AlignedHalf.family {P Q : ℕ → X} {t : X} (h : AlignedHalf M x t d b P Q)
    (f : Flat M x) {i j : ℕ} (le : i ≤ j) : Family M x d b (P i,Q j) := by
  have k := h.graph.blue
  have r := h.graph.red
  have m := (h.root j).2
  have n := reverseRed M (show Red (M.L (P i) (Q j)) from (h.graph.early i j le).symm ▸ r)
  exact ⟨(h.root i).1,m,n,tailOf r (br k) (oppositeOutside r m) (f r m)
    (h.root i).1 n h.bound (flip M k (h.between i).1)
      (fun z ↦ rb (reverseRed M z) k (h.between j).2)⟩

/-- Any finite selection of rows and columns of the aligned half-graph
has infinitely many simultaneous common red neighbours blue to x. -/
theorem AlignedHalf.commonPages {P Q : ℕ → X} {t : X} (h : AlignedHalf M x t d b P Q)
    (f : Flat M x) (F : Finset ℕ) :
    Set.Infinite {w | Blue (M.L x w) ∧ ∀ i ∈ F, ∀ j ∈ F, Page M (P i) (Q j) w} := by
  classical
  let G := F.image (fun i ↦ (P i,Q i))
  have sub (e) (u : e ∈ G) : Family M x d b e := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
    exact h.family f le_rfl
  apply (IntervalEdge.commonPages f h.graph.red h.graph.blue G sub).mono
  intro w hw
  have edge (i) (m : i ∈ F) : Page M (P i) (Q i) w :=
    hw.2 _ (Finset.mem_image_of_mem _ m)
  exact ⟨hw.1,fun i u j v ↦ ⟨(edge i u).1,(edge j v).2⟩⟩

end IntervalEdge
open Cslib.RelationAlgebra IntervalEdge

/-- For each cyclic red triangle through x, either x has a gap in one
of its two orders or the given triangle extends to a whole rectangle. -/
theorem catalogGapOrRectangle {X : Type*} {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    {x p y : X} {d : ℕ} (r : Red d) :
    let R := sound.repOfNetwork sat
    R.L x p = d → R.L p y = d → R.L y x = d →
    RootRectangle R x p y d ∨
    ∃ z u q v a, Red a ∧ R.L x z = 3 - a ∧ R.L x u = a ∧ R.L x q = a ∧
      R.L x v = a ∧ R.L u q = 3 ∧ R.L q v = 3 ∧ R.L u v = 3 ∧
      R.L u z = 3 ∧ R.L z v = 3 ∧ R.L q z = a := by
  intro R i j h
  by_cases f : Flat R x
  · exact .inl (rectangle f r i (rev r h) (reverseRed R (j.symm ▸ r)))
  unfold Flat ConvexAt at f
  push Not at f
  obtain ⟨z,a,s,k,u,q,v,l,m,n,g,t,o,b,e⟩ := f
  exact .inr ⟨z,u,q,v,a,s,k,l,m,n,g,t,step R (.inl rfl) g t (comparable R s l n),o,b,
    (cyc s m (k.symm ▸ rr s) (reverseRed R e)).2⟩

end RACatalog.S0N2.RA79
