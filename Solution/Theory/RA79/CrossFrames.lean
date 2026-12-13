/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Splitters
public import Solution.Theory.RA79.Aligned
public import Solution.Theory.RA79.WallColour

/-!
# Finite sets of common neighbours in 79₈₃

In the absence of a half-graph, any fixed number of points of a rich set
have a common red neighbour drawn from a finite list. Consequently no
return over a sufficiently large test can lie entirely in that rich set.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} (M : code.Rep X)

private theorem chainOfLabels (x : ℕ → X) {b : Fin 5} (nz : 0 < b.val)
    (e : ∀ i j, i < j → M.L (x i) (x j) = b.val) : BlueChain M x := by
  have nr : ¬ Red b.val := fun r ↦ comparable M r (e 0 1 (by decide)) (e 0 2 (by decide))
    (by rw [e 1 2 (by decide)]; exact r)
  exact ⟨_,by unfold Red at nr; omega,e⟩

variable (none : ∀ x y a b, ¬ HalfGraph M x y a b)

include none in
/-- The list can be required to avoid a finite set and see any fixed
finite sample of A in red. -/
theorem finiteCommonList {A B : X → Prop} (r : RichIn M A B) (ι : Type*) [Finite ι]
    (E : Finset X) :
    ∃ F : Finset X, ∀ t : ι → X, (∀ i, A (t i)) →
      ∃ z ∈ F, z ∉ E ∧ B z ∧ (∀ x ∈ E, A x → Red (M.L x z)) ∧ ∀ i, Red (M.L (t i) z) := by
  classical
  let := Fintype.ofFinite ι
  by_contra! bad
  let N : Option ι := Option.none
  let good (p : Option ι → X) := (∀ i, A (p (some i))) ∧
    p N ∉ E ∧ B (p N) ∧ ∀ x ∈ E, A x → Red (M.L x (p N))
  let rel (p q : Option ι → X) := (∀ i, p i ≠ q N) ∧
    (∀ i, Red (M.L (p (some i)) (q N))) ∧ ∃ i, ¬ Red (M.L (q (some i)) (p N))
  have more (F : Finset (Option ι → X)) (g : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, rel p q := by
    let G := E ∪ F.biUnion (fun p ↦ Finset.univ.image p)
    obtain ⟨t,a,b⟩ := bad G
    obtain ⟨z,out,bz,m⟩ := r G
    let q := fun u : Option ι ↦ Option.elim u z t
    refine ⟨q,⟨a,fun e ↦ out (Finset.mem_union_left _ e),bz,
      fun x e ↦ m x (Finset.mem_union_left _ e)⟩,fun p h ↦ ?_⟩
    have mem (i) : p i ∈ G := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p,h,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    exact ⟨fun i e ↦ out ((show p i = z from e) ▸ mem i),
      fun i ↦ m _ (mem _) ((g p h).1 i),b _ (mem N) (g p h).2.1 (g p h).2.2.1 (g p h).2.2.2⟩
  obtain ⟨p,_,s⟩ := exists_seq_of_forall_finset_exists good rel more
  let c (i j : ℕ) (u v : Option ι) : Fin 5 := ⟨M.L (p i u) (p j v),M.lt _ _⟩
  obtain ⟨k,d,inc,hom⟩ := thin c
  let q (u : Option ι) (i : ℕ) := p (k i) u
  have eq (u v) (i j : ℕ) (lt : i < j) : M.L (q u i) (q v j) = (d u v).val :=
    congrArg (fun f ↦ (f u v).val) (hom i j lt)
  have h (i j : ℕ) (lt : i < j) := s _ _ (inc lt)
  obtain ⟨i,no⟩ := (h 0 1 (by decide)).2.2
  let I := some i
  have no' : ¬ Red (d N I).val := by
    rw [← eq N I 0 1 (by decide)]
    exact fun r ↦ no (reverseRed M r)
  have red : Red (d I N).val := by
    rw [← eq I N 0 1 (by decide)]
    exact (h 0 1 (by decide)).2.1 i
  have nz (u) : 0 < (d u N).val := Nat.pos_of_ne_zero fun e ↦
    (h 0 1 (by decide)).1 u ((M.eq_zero_iff _ _).mp ((eq u N 0 1 (by decide)).trans e))
  have diff : q I 0 ≠ q I 2 := by
    intro same
    apply no'
    rw [← eq N I 1 2 (by decide),← same]
    exact reverseRed M ((eq I N 0 1 (by decide)).symm ▸ red)
  have ni : 0 < (d I I).val := Nat.pos_of_ne_zero fun e ↦
    diff ((M.eq_zero_iff _ _).mp ((eq I I 0 2 (by decide)).trans e))
  have nn : 0 < (d N I).val := by
    apply Nat.pos_of_ne_zero
    intro e
    have a := (M.eq_zero_iff _ _).mp ((eq N I 0 2 (by decide)).trans e)
    have b := (M.eq_zero_iff _ _).mp ((eq N I 1 2 (by decide)).trans e)
    exact (h 0 1 (by decide)).1 N (a.trans b.symm)
  exact no' ((halfGraphSymmetry none (chainOfLabels M _ ni (eq I I))
    (chainOfLabels M _ (nz N) (eq N N)) (nz I) nn (eq I N) (eq N I)).mp red)

private theorem collide {x u v : X} (r : Red (M.L x v))
    {G : Finset X} (p : ∃ y ∈ G, M.L x y = M.L x u ∧ Red (M.L y v)) :
    M.L x u ≠ M.L x v := by
  obtain ⟨y,_,e,h⟩ := p
  exact fun eq ↦ comparable M r (e.trans eq) rfl h

private theorem threeRed {a b c : ℕ} (i : Red a) (j : Red b) (k : Red c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  unfold Red at *
  omega

/-- No point of the old test can meet all three roles of a return over
the enlarged test in red. -/
theorem noTripleContact (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ l h w, Return M G l h w → ∀ x ∈ F,
      Red (M.L x l) → Red (M.L x h) → Red (M.L x w) → False := by
  obtain ⟨G,s,t⟩ := roleContacts M F
  refine ⟨G,s,fun l h w r x m a b c ↦ ?_⟩
  obtain ⟨p,q,_⟩ := t l h w r x m
  exact threeRed a b c (collide M b (p a).1) (collide M c (p a).2) (collide M c (q b).2)

include none in
theorem noRichReturn {A : X → Prop} (r : Rich M A) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w → A l → A h → A w → False := by
  have b : RichIn M A (fun _ ↦ True) := by
    intro F
    obtain ⟨z,o,t⟩ := r F
    exact ⟨z,o,trivial,t⟩
  obtain ⟨F,test⟩ := finiteCommonList M none b (Fin 3) ∅
  obtain ⟨G,_,bad⟩ := noTripleContact M F
  refine ⟨G,fun l h w ret a d c ↦ ?_⟩
  let t (i : Fin 3) := if i.val = 0 then l else if i.val = 1 then h else w
  obtain ⟨x,m,_,_,_,s⟩ := test t (fun i ↦ by unfold t; split_ifs <;> assumption)
  exact bad l h w ret x m (reverseRed M (s 0)) (reverseRed M (s 1)) (reverseRed M (s 2))

/-- Every sufficiently accurate return has exactly one or two points in
the wall of a fixed frame. -/
theorem Frame.crossingTest {M : code.Rep X} (P : Frame M)
    (free : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w →
      (P.W l ∨ P.W h ∨ P.W w) ∧ ¬ (P.W l ∧ P.W h ∧ P.W w) := by
  classical
  obtain ⟨A,a⟩ := noRichReturn M free P.richL
  obtain ⟨B,b⟩ := noRichReturn M free P.richW
  obtain ⟨C,c⟩ := P.excludeHighTest free
  refine ⟨A ∪ B ∪ C,fun l h w r ↦ ?_⟩
  have sub {D} (s : D ⊆ A ∪ B ∪ C) : Return M D l h w :=
    ⟨r.edge,r.up,r.down,fun x m ↦ r.low x (s m),fun x m ↦ r.high x (s m)⟩
  refine ⟨?_,fun ⟨u,v,t⟩ ↦ b _ _ _ (sub (by intro x m; simp [m])) u v t⟩
  by_contra! n
  have go (x y) (out : ¬ P.W x) (ly : P.L y) (xy : M.L x y = P.b) : P.L x :=
    (P.cover x).resolve_right (not_or.mpr ⟨fun hx ↦ P.cut x y hx ly xy,out⟩)
  have bad := a _ _ _ (sub (by intro x m; simp [m]))
  rcases P.blue with e|e
  · have ll := (P.cover l).resolve_right (not_or.mpr ⟨c l (by
      rw [e]; exact fun x m ↦ r.low x (Finset.mem_union_right _ m)),n.1⟩)
    have lw := go w l n.2.2 ll (r.down.trans e.symm)
    exact bad ll (go h w n.2.1 lw (r.up.trans e.symm)) lw
  have lh := (P.cover h).resolve_right (not_or.mpr ⟨c h (by
    rw [e]; exact fun x m ↦ r.high x (Finset.mem_union_right _ m)),n.2.1⟩)
  have lw := go w h n.2.2 lh ((flip M (.inl rfl) r.up).trans e.symm)
  exact bad (go l w n.1 lw ((flip M (.inl rfl) r.down).trans e.symm)) lh lw

include none in
/-- A single test works simultaneously for both orientations and all
walls in any prescribed finite family. -/
theorem crossingFamily {ι : Type*} [Finite ι] (P : ι → Frame M) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w → ∀ i,
      ((P i).W l ∨ (P i).W h ∨ (P i).W w) ∧ ¬ ((P i).W l ∧ (P i).W h ∧ (P i).W w) := by
  classical
  let := Fintype.ofFinite ι
  choose test ok using fun i ↦ (P i).crossingTest none
  refine ⟨Finset.univ.biUnion test,fun l h w r i ↦ ok i _ _ _ ?_⟩
  have sub : test i ⊆ Finset.univ.biUnion test :=
    fun _ m ↦ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩
  exact ⟨r.edge,r.up,r.down,fun x m ↦ r.low x (sub m),fun x m ↦ r.high x (sub m)⟩

end RACatalog.S0N2.RA79
