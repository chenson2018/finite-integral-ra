/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.CrossFrames
public import Solution.Theory.RA79.Signed

/-!
# Comparing three roles in a sequence of returns in 79₈₃

Without a half-graph, thin any cofinal supply of returns so the red
pairs of roles at distinct indices form a path on the three roles.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} {M : code.Rep X}

private theorem turn {x y z : X} (xy : Red (M.L x y)) (xz : Red (M.L x z))
    (yz : Red (M.L y z)) : M.L y z = M.L x y ∧ M.L z x = M.L x y := by
  rcases xy with e|e
  · rw [e]
    exact redTriangle M e xz yz
  have f : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,e]; rfl
  obtain ⟨a,b⟩ := redTriangle M f yz xz
  rw [M.L_conv sound.lawful z y,M.L_conv sound.lawful x z,a,b,e]
  exact ⟨rfl,rfl⟩

private theorem hitRole {F : Finset X} {l h w z : X} (r : Return M F l h w) (m : z ∈ F) :
    Red (M.L z l) ∨ Red (M.L z h) ∨ Red (M.L z w) := by
  have ne : M.L z w ≠ 0 := by
    intro e
    have a := r.high _ m
    rw [(M.eq_zero_iff _ _).mp e,flip M (.inl rfl) r.up] at a
    unfold Red at a
    omega
  obtain ⟨a,b⟩ := r.sides m
  have bound : M.L z w < 5 := M.lt _ _
  unfold Red at *
  omega

/-- For a blue pair x,y, rule out the cyclic orientations with x
and y playing the roles of a high and a middle point at a later row. -/
theorem excludeCycleTest (M : code.Rep X) {x y} (xy : M.L x y = 3) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w → ∀ d, Red d →
      M.L l x = d → M.L x w = d → M.L h y = d → M.L y l = d → False := by
  classical
  have ne : x ≠ y := by rintro rfl; rw [M.L_self] at xy; omega
  obtain ⟨p,a,b⟩ := redPath M (.inl rfl) ne (by omega)
  obtain ⟨q,c,e⟩ := redPath M (.inr rfl) ne (by omega)
  refine ⟨{p,q},fun l h w r d rd lx xw hy yl ↦ ?_⟩
  obtain ⟨z,m,xz,zy⟩ : ∃ z ∈ ({p,q} : Finset X), M.L x z = d ∧ M.L z y = d := by
    rcases rd with rfl|rfl
    · exact ⟨p,by simp,a,b⟩
    exact ⟨q,by simp,c,e⟩
  have nz := comparable M rd xz xw
  have nh := sameRed M (show Red (M.L z y) by rw [zy]; exact rd) (zy.trans hy.symm)
  have zl := (hitRole r m).resolve_right (not_or.mpr ⟨nh,nz⟩)
  have t := (turn (show Red (M.L l x) by rw [lx]; exact rd) (reverseRed M zl)
    (by rw [xz]; exact rd)).2.trans lx
  exact sameRed M zl (t.trans yl.symm) (by rw [zy]; exact rd)

/-- Blue across the two extremes forces red between the middle and
each extreme off the diagonal. -/
private theorem forcedDiagonals {l h w L H W : X}
    (up : M.L h w = 3) (down : M.L w l = 3)
    (u : M.L H W = 3) (v : M.L W L = 3)
    (a : M.L l H = 3) (b : M.L L h = 3)
    (nw : ¬ Red (M.L w W)) (r : Red (M.L w H) ↔ Red (M.L h W))
    (s : Red (M.L w L) ↔ Red (M.L l W)) :
    Red (M.L h W) ∧ Red (M.L l W) := by
  have bad (f : M.L w W = 3) (g : M.L W w = 3) : False := by
    have := flip M (.inl rfl) g
    omega
  have rev := fun x ↦ nw (reverseRed M x)
  constructor
  · by_contra n
    exact bad (step M (.inl rfl) (step M (.inl rfl) down a (mt r.mp n)) u nw)
      (step M (.inl rfl) (step M (.inl rfl) v b (fun t ↦ n (reverseRed M t))) up rev)
  by_contra n
  exact bad (step M (.inl rfl) down (step M (.inl rfl) a u n) nw)
    (step M (.inl rfl) v (step M (.inl rfl) b up (fun t ↦ n (s.mp (reverseRed M t)))) rev)

/-- For distinct rows, exactly two of the three pairs of roles are red.
Indices 0, 1 and 2 mean low, high and middle, respectively. -/
def TwoRedPairs (A B C : Prop) :=
  (¬ A ∧ B ∧ C) ∨ (A ∧ ¬ B ∧ C) ∨ (A ∧ B ∧ ¬ C)

private theorem classify {p : (Fin 3) → ℕ → X}
    (row : ∀ i, M.L (p 1 i) (p 2 i) = 3 ∧ M.L (p 2 i) (p 0 i) = 3)
    (test : ∃ F, Return M F (p 0 1) (p 1 1) (p 2 1) ∧ (∀ u, p u 0 ∈ F) ∧
      ∀ d, Red d → M.L (p 0 1) (p 1 0) = d → M.L (p 1 0) (p 2 1) = d →
        M.L (p 1 1) (p 2 0) = d → M.L (p 2 0) (p 0 1) = d → False)
    {d : Fin 3 → Fin 3 → Fin 5} (eq : ∀ u v i j, i < j → M.L (p u i) (p v j) = (d u v).val)
    (sym : ∀ u v, Red (d u v).val ↔ Red (d v u).val) (nr : ¬ Red (d 2 2).val) :
    TwoRedPairs (Red (d 0 1).val) (Red (d 1 2).val) (Red (d 0 2).val) := by
  obtain ⟨F,r,mem,no⟩ := test
  have t (u v) := eq u v 0 1 (by decide)
  have s (u v) : Red (M.L (p u 0) (p v 1)) ↔ Red (M.L (p v 0) (p u 1)) := by
    rw [t,t]; exact sym u v
  have n : ¬ Red (M.L (p 2 0) (p 2 1)) := by rw [t]; exact nr
  by_cases a : Red (d 0 1).val
  · have someRed := (or_assoc.mpr (hitRole r (mem 2))).resolve_right n
    have b := someRed.imp (s 2 0).mp (s 2 1).mp
    rw [t 0 2,t 1 2] at b
    have ex (u : Red (d 1 2).val) (v : Red (d 0 2).val) : False := by
      have m (i) (lt : i < 2) : M.L (p 0 2) (p 1 i) = M.L (p 0 1) (p 1 0) := by
        rw [M.L_conv sound.lawful (p 1 i) _,M.L_conv sound.lawful (p 1 0) (p 0 1),
          eq _ _ i _ lt,t]
      have h : Red (M.L (p 0 1) (p 1 0)) :=
        reverseRed M (by rw [t]; exact (sym 0 1).mp a)
      obtain ⟨c,_⟩ := turn (show Red (M.L (p 0 2) (p 1 0)) by rw [m _ (by decide)]; exact h)
        (show Red (M.L (p 0 2) (p 2 1)) by
          apply reverseRed M; rw [eq _ _ 1 2 (by decide)]; exact (sym 0 2).mp v)
        (by rw [t]; exact u)
      obtain ⟨f,g⟩ := turn (show Red (M.L (p 0 2) (p 1 1)) by rw [m _ (by decide)]; exact h)
        (show Red (M.L (p 0 2) (p 2 0)) by
          apply reverseRed M; rw [eq _ _ 0 2 (by decide)]; exact (sym 0 2).mp v)
        (by apply reverseRed M; rw [t]; exact (sym 1 2).mp u)
      apply no _ h rfl (c.trans (m 0 (by decide))) (f.trans (m 1 (by decide)))
      rw [eq 2 0 0 2 (by decide)] at g
      exact (t _ _).trans (g.trans (m 1 (by decide)))
    exact b.elim (fun c ↦ .inr (.inl ⟨a,fun u ↦ ex u c,c⟩))
      (fun u ↦ .inr (.inr ⟨a,u,ex u⟩))
  have lo := (r.low _ (mem 1)).resolve_left (by rw [t]; exact mt (sym 1 0).mp a)
  have hi := (r.high _ (mem 0)).resolve_left (by rw [t]; exact a)
  obtain ⟨b,c⟩ := forcedDiagonals (row 0).1 (row 0).2 r.up r.down hi
    (flip M (.inr rfl) lo) n (s 2 1) (s 2 0)
  rw [t] at b c
  exact .inl ⟨a,b,c⟩

/-- Any extra requirements on single rows are preserved, provided
they allow returns over arbitrarily large tests. -/
theorem returnPatterns (M : code.Rep X) (free : ∀ x y a b, ¬ HalfGraph M x y a b)
    (T : X → X → X → Prop) (R : X → X → X → X → Prop)
    (supply : ∀ F : Finset X, ∃ l h w, Return M F l h w ∧ T l h w ∧ ∀ x ∈ F, R x l h w)
    (E : Finset X) :
    ∃ (p : Fin 3 → ℕ → X) (d : Fin 3 → Fin 3 → Fin 5),
      (∀ i, Return M E (p 0 i) (p 1 i) (p 2 i) ∧ T (p 0 i) (p 1 i) (p 2 i) ∧
        ∀ x ∈ E, R x (p 0 i) (p 1 i) (p 2 i)) ∧
      (∀ i j, i < j → ∀ u, R (p u i) (p 0 j) (p 1 j) (p 2 j)) ∧
      (∀ u, BlueChain M (p u)) ∧
      (∀ u v i j, i < j → M.L (p u i) (p v j) = (d u v).val) ∧
      (∀ u v, Red (d u v).val ↔ Red (d v u).val) ∧
      TwoRedPairs (Red (d 0 1).val) (Red (d 1 2).val) (Red (d 0 2).val) := by
  classical
  let good (p : Fin 3 → X) := Return M E (p 0) (p 1) (p 2) ∧ T (p 0) (p 1) (p 2) ∧
    ∀ x ∈ E, R x (p 0) (p 1) (p 2)
  let rel (p q : Fin 3 → X) :=
    (∀ u v, p u ≠ q v) ∧ (∀ u, R (p u) (q 0) (q 1) (q 2)) ∧
    ∃ F, Return M F (q 0) (q 1) (q 2) ∧ (∀ u, p u ∈ F) ∧
      ∀ d, Red d → M.L (q 0) (p 1) = d → M.L (p 1) (q 2) = d →
        M.L (q 1) (p 2) = d → M.L (p 2) (q 0) = d → False
  have more (S : Finset (Fin 3 → X)) (g : ∀ p ∈ S, good p) :
      ∃ q, good q ∧ ∀ p ∈ S, rel p q := by
    choose! test ok using fun p m ↦ excludeCycleTest M (g p m).1.up
    let F := E ∪ S.biUnion (fun p ↦ test p ∪ Finset.univ.image p)
    obtain ⟨l,h,w,r,t,z⟩ := supply F
    let q (i : Fin 3) := if i.val = 0 then l else if i.val = 1 then h else w
    have out (v) : q v ∉ F := by
      intro m
      unfold q at m
      split_ifs at m
      · have := r.low _ m
        rw [M.L_self] at this
        unfold Red at this; omega
      · have := r.high _ m
        rw [M.L_self] at this
        unfold Red at this; omega
      have := r.high _ m
      rw [flip M (.inl rfl) r.up] at this
      unfold Red at this; omega
    have sub {D} (s : D ⊆ F) : Return M D l h w :=
      ⟨r.edge,r.up,r.down,fun x m ↦ r.low x (s m),fun x m ↦ r.high x (s m)⟩
    refine ⟨q,⟨sub Finset.subset_union_left,t,fun x m ↦ z x (Finset.mem_union_left _ m)⟩,
      fun p m ↦ ?_⟩
    have inc : test p ∪ Finset.univ.image p ⊆ F := fun _ o ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,m,o⟩)
    have mem (u) : p u ∈ F := inc (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
    exact ⟨fun u v e ↦ out v (e ▸ mem u),fun u ↦ z _ (mem u),F,r,mem,
      ok p m _ _ _ (sub (Finset.subset_union_left.trans inc))⟩
  obtain ⟨p,g,s⟩ := exists_seq_of_forall_finset_exists good rel more
  let c (i j : ℕ) (u v : Fin 3) : Fin 5 := ⟨M.L (p i u) (p j v),M.lt _ _⟩
  obtain ⟨k,d,inc,hom⟩ := thin c
  let q (u : Fin 3) (i : ℕ) := p (k i) u
  have eq (u v) (i j : ℕ) (lt : i < j) : M.L (q u i) (q v j) = (d u v).val :=
    congrArg (fun f ↦ (f u v).val) (hom i j lt)
  have e := s _ _ (inc (show 0 < 1 by decide))
  have nz (u v) : 0 < (d u v).val := Nat.pos_of_ne_zero fun a ↦
    e.1 u v ((M.eq_zero_iff _ _).mp ((eq u v 0 1 (by decide)).trans a))
  have nr (u) : ¬ Red (d u u).val := fun r ↦ comparable M r
    (eq u u 0 1 (by decide)) (eq u u 0 2 (by decide)) (by rw [eq u u 1 2 (by decide)]; exact r)
  have chain (u) : BlueChain M (q u) := by
    have := nr u
    have := nz u u
    exact ⟨_,by unfold Red at *; omega,eq u u⟩
  have sym (u v) := halfGraphSymmetry free (chain u) (chain v) (nz u v) (nz v u)
    (eq u v) (eq v u)
  exact ⟨q,d,fun i ↦ g (k i),fun i j h ↦ (s _ _ (inc h)).2.1,chain,eq,sym,
    classify (fun i ↦ ⟨(g (k i)).1.up,(g (k i)).1.down⟩) e.2.2 eq sym (nr 2)⟩

/-- When the returns converge to a fixed frame, both extremes lie in
its wall exactly in the induced matching case. Otherwise just one does. -/
theorem Frame.extremePattern (P : Frame M) (free : ∀ x y a b, ¬ HalfGraph M x y a b)
    (supply : ∀ F : Finset X, ∃ l h w, Return M F l h w ∧ ∀ x ∈ F, M.L x w = P.f x)
    (E : Finset X) :
    ∃ l h w : ℕ → X, (∀ i, Return M E (l i) (h i) (w i) ∧ ∀ x ∈ E, M.L x (w i) = P.f x) ∧
      BlueChain M l ∧ BlueChain M h ∧ BlueChain M w ∧
      ((∀ i, P.W (l i) ∧ P.W (h i)) ∧ (∀ i j, i ≠ j → ¬ Red (M.L (l i) (h j))) ∨
        ((∀ i, P.W (l i) ∧ ¬ P.W (h i)) ∨ (∀ i, P.W (h i) ∧ ¬ P.W (l i))) ∧
          ∀ i j, Red (M.L (l i) (h j))) := by
  obtain ⟨p,d,g,r,c,e,s,t⟩ := returnPatterns M free (fun _ _ _ ↦ True)
    (fun x _ _ w ↦ M.L x w = P.f x) (fun F ↦ by
      obtain ⟨l,h,w,b,u⟩ := supply F
      exact ⟨l,h,w,b,trivial,u⟩) E
  refine ⟨p 0,p 1,p 2,fun i ↦ ⟨(g i).1,(g i).2.2⟩,c 0,c 1,c 2,?_⟩
  have wall (u i) : P.W (p u i) ↔ Red (d u 2).val := by
    rw [← e u 2 i (i+1) (by omega),r i (i+1) (by omega)]
    refine ⟨P.fw _,fun h ↦ (P.forward.cover _).resolve_left (fun l ↦ ?_) |>.resolve_left
      (fun a ↦ ?_)⟩
    · rw [show P.f _ = 3 from l] at h
      unfold Red at h; omega
    · rw [show P.f _ = 4 from a] at h
      unfold Red at h; omega
  have cross (i j) (ne : i ≠ j) : Red (M.L (p 0 i) (p 1 j)) ↔ Red (d 0 1).val := by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [e _ _ _ _ h]
    have k : Red (M.L (p 0 i) (p 1 j)) ↔ Red (M.L (p 1 j) (p 0 i)) :=
      ⟨reverseRed M,reverseRed M⟩
    rw [k,e _ _ _ _ h,s]
  have full (a : Red (d 0 1).val) (i j) : Red (M.L (p 0 i) (p 1 j)) := by
    by_cases u : i = j
    · subst j; exact (g i).1.edge
    exact (cross _ _ u).mpr a
  rcases t with ⟨a,b,z⟩|⟨a,b,z⟩|⟨a,b,z⟩
  · exact .inl ⟨fun i ↦ ⟨(wall _ _).mpr z,(wall _ _).mpr b⟩,
      fun i j n ↦ mt (cross i j n).mp a⟩
  · exact .inr ⟨.inl (fun i ↦ ⟨(wall _ _).mpr z,mt (wall _ _).mp b⟩),full a⟩
  exact .inr ⟨.inr (fun i ↦ ⟨(wall _ _).mpr b,mt (wall _ _).mp z⟩),full a⟩

end RACatalog.S0N2.RA79
