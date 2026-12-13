/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Aligned

/-!
# Infinite red bicliques or nested common neighbours for 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) {A B C D : X → Prop}

/-- Both infinite sets are fixed simultaneously. -/
def Biclique :=
  ∃ S T : Set X, S.Infinite ∧ T.Infinite ∧ ∀ x ∈ S, ∀ y ∈ T, Red (M.L x y)

/-- Alternate the two kinds of common neighbour. -/
theorem bicliqueOfMutual (ab : RichIn M A B) (ba : RichIn M B A) : Biclique M := by
  classical
  let good (p : X × X) := A p.1 ∧ B p.2 ∧ Red (M.L p.1 p.2)
  let sep (p q : X × X) := p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ Red (M.L p.1 q.2) ∧ Red (M.L q.1 p.2)
  have : Std.Symm sep := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩⟩
  have more (F : Finset (X × X)) (old : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, sep p q := by
    let G := F.image Prod.fst ∪ F.image Prod.snd
    obtain ⟨x,ox,ax,hit⟩ := ba G
    obtain ⟨y,oy,by',red⟩ := ab (insert x G)
    refine ⟨(x,y),⟨ax,by',red x (by simp) ax⟩,fun p hp ↦ ?_⟩
    have a : p.1 ∈ G := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    have b : p.2 ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    exact ⟨fun e ↦ ox ((show p.1 = x from e) ▸ a),
      fun e ↦ oy (Finset.mem_insert_of_mem ((show p.2 = y from e) ▸ b)),
      red _ (Finset.mem_insert_of_mem a) (old p hp).1,reverseRed M (hit _ b (old p hp).2.1)⟩
  obtain ⟨f,g,s⟩ := exists_seq_of_forall_finset_exists' good sep more
  have a : Function.Injective (fun n ↦ (f n).1) := fun _ _ e ↦
    Classical.byContradiction fun ne ↦ (s ne).1 e
  have b : Function.Injective (fun n ↦ (f n).2) := fun _ _ e ↦
    Classical.byContradiction fun ne ↦ (s ne).2.1 e
  refine ⟨_,_,Set.infinite_range_of_injective a,Set.infinite_range_of_injective b,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  by_cases e : i = j
  · exact e ▸ (g i).2.2
  · exact (s e).2.2.1

theorem RichIn.restrict {M : code.Rep X} (a : RichIn M A B)
    (sub : ∀ x, C x → A x) : RichIn M C B := by
  intro F
  obtain ⟨y,o,m,h⟩ := a F
  exact ⟨y,o,m,fun x hx e ↦ h x hx (sub x e)⟩

theorem RichIn.avoid {M : code.Rep X} (a : RichIn M A B)
    (small : Set.Finite {x | B x ∧ ¬ C x}) : RichIn M A C := by
  classical
  intro F
  obtain ⟨y,o,m,h⟩ := a (F ∪ small.toFinset)
  have c : C y := Classical.byContradiction fun n ↦
    o (Finset.mem_union_right _ (small.mem_toFinset.mpr ⟨m,n⟩))
  exact ⟨y,fun e ↦ o (Finset.mem_union_left _ e),c,fun x hx ↦ h x (Finset.mem_union_left _ hx)⟩

theorem RichIn.split {M : code.Rep X} (a : RichIn M A B)
    (small : Set.Finite {x | B x ∧ ¬ (C x ∨ D x)}) :
    RichIn M A (fun x ↦ B x ∧ C x) ∨ RichIn M A (fun x ↦ B x ∧ D x) := by
  classical
  unfold RichIn
  by_contra! n
  obtain ⟨⟨F,l⟩,G,r⟩ := n
  obtain ⟨y,o,b,t⟩ := a (F ∪ G ∪ small.toFinset)
  have d : C y ∨ D y := Classical.byContradiction fun e ↦
    o (Finset.mem_union_right _ (small.mem_toFinset.mpr ⟨b,e⟩))
  rcases d with p | p
  · obtain ⟨x,hx,ax,miss⟩ := l y (fun e ↦ o (by simp [e])) ⟨b,p⟩
    exact miss (t x (by simp [hx]) ax)
  · obtain ⟨x,hx,ax,miss⟩ := r y (fun e ↦ o (by simp [e])) ⟨b,p⟩
    exact miss (t x (by simp [hx]) ax)

theorem RichIn.inf {M : code.Rep X} (a : RichIn M A B) : Set.Infinite {x | B x} := by
  classical
  intro f
  obtain ⟨y,o,m,_⟩ := a f.toFinset
  exact o (f.mem_toFinset.mpr m)

theorem overlap (none : ¬ Nested M) (b : Rich M B) (a : RichIn M A B) :
    Set.Finite {x | B x ∧ A x} := by
  by_contra n
  exact none ⟨B,fun x ↦ B x ∧ A x,b,fun _ t ↦ t.1,n,a.restrict (fun _ t ↦ t.2)⟩

private theorem exclude (no : ¬ Biclique M) (a : RichIn M A B) (b : RichIn M C A)
    (sub : ∀ x, B x → C x) : False :=
  no (bicliqueOfMutual M a (b.restrict sub))

namespace Partition

variable {M} (P : Partition M)

/-- If the two configurations are absent, the new classes contain the
old ones in cyclic order, up to finite exceptions. -/
theorem rotation (Q : Frame M) (f : P.Follows Q.forward)
    (none : ¬ Nested M) (no : ¬ Biclique M)
    (l : Rich M P.L) (h : Rich M P.H) (w : Rich M P.W)
    (lh : RichIn M P.L P.H) (wl : RichIn M P.W P.L) :
    Set.Finite {x | P.L x ∧ ¬ Q.forward.H x} ∧
    Set.Finite {x | P.H x ∧ ¬ Q.forward.W x} ∧
    Set.Finite {x | P.W x ∧ ¬ Q.forward.L x} := by
  classical
  let R := Q.forward
  have ll := overlap M none l f.1
  have alt := wl.split (C := R.H) (D := R.W) (ll.subset (by
    rintro x ⟨lx,n⟩
    exact ⟨lx,(R.cover x).resolve_right n⟩))
  -- Neighbours of W in L cannot come from a new class that itself
  -- gets all its common neighbours in W.
  have force : RichIn M R.H P.H ∧ RichIn M R.W P.W ∧
      RichIn M P.W (fun x ↦ P.L x ∧ R.H x) := by
    rcases f.2 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,_⟩
    · exact ⟨a,b,alt.resolve_right fun t ↦ exclude M no t b (fun _ p ↦ p.2)⟩
    · exact (alt.elim (fun t ↦ exclude M no t a (fun _ p ↦ p.2))
        (fun t ↦ exclude M no t b (fun _ p ↦ p.2))).elim
    · have t := alt.resolve_left fun t ↦ exclude M no t a (fun _ p ↦ p.2)
      exact (t.inf (overlap M none l b)).elim
  obtain ⟨a,b,t⟩ := force
  have hh := overlap M none h a
  have ww := overlap M none w b
  -- The two cuts forbid both blue directions across these intersections.
  have hl : Set.Finite {y | P.H y ∧ R.L y} := by
    by_contra inf
    apply no
    refine ⟨_,_,t.inf,inf,?_⟩
    rintro x ⟨lx,qx⟩ y ⟨hy,qy⟩
    have xy := R.cut x y qx qy
    have yx := P.cut y x hy lx
    have bound : M.L x y < 5 := M.lt _ _
    have nz : M.L x y ≠ 0 := by
      intro e
      have eq := (M.eq_zero_iff _ _).mp e
      subst y
      change Q.f x = 3 at qy
      change Q.f x = 4 at qx
      omega
    have back : M.L x y ≠ 4 := fun e ↦ yx (flip M (.inr rfl) e)
    unfold Red
    omega
  have hw : Set.Finite {y | P.H y ∧ ¬ R.W y} := by
    apply (hl.union hh).subset
    rintro x ⟨hx,n⟩
    rcases R.cover x with l | h | w
    · exact .inl ⟨hx,l⟩
    · exact .inr ⟨hx,h⟩
    · exact (n w).elim
  have lw := overlap M none (show Rich M R.W from Q.richW) (lh.avoid hw)
  have wh := overlap M none (show Rich M R.H from Q.colourRich (.inr rfl))
    (t.avoid (C := R.H) (Set.finite_empty.subset (fun _ p ↦ (p.2 p.1.2).elim)))
  refine ⟨(ll.union lw).subset ?_,hw,(ww.union wh).subset ?_⟩
  · rintro x ⟨lx,n⟩
    rcases R.cover x with l | h | w
    · exact .inl ⟨lx,l⟩
    · exact (n h).elim
    · exact .inr ⟨w,lx⟩
  · rintro x ⟨wx,n⟩
    rcases R.cover x with l | h | w
    · exact (n l).elim
    · exact .inr ⟨h,wx⟩
    · exact .inl ⟨wx,w⟩

/-- A one-way blue cut and common neighbours in the other direction
prevent arbitrarily high points on the lower side. -/
private theorem boundedHigh (no : ¬ Biclique M) (ab : RichIn M A B)
    (cut : ∀ x y, B x → A y → M.L x y ≠ 3) :
    ∃ F : Finset X, ∀ y, A y → (∀ x ∈ F, Red (M.L x y) ∨ M.L x y = 3) → False := by
  classical
  by_contra! n
  apply no
  apply bicliqueOfMutual M ab
  intro F
  obtain ⟨y,a,t,_⟩ := n F
  refine ⟨y,fun e ↦ ?_,a,fun x hx bx ↦ (t x hx).resolve_right (cut x y bx a)⟩
  have z := t y e
  rw [M.L_self] at z
  unfold Red at z
  omega

theorem obstruction [Nonempty X] (none : ¬ Nested M) (no : ¬ Biclique M)
    (l : Rich M P.L) (h : Rich M P.H) (w : Rich M P.W)
    (wl : RichIn M P.W P.L) : False := by
  classical
  have lh : RichIn M P.L P.H := by
    rcases locate M P.cover l with a | a | a
    · exact (no (bicliqueOfMutual M a a)).elim
    · exact a
    · exact (no (bicliqueOfMutual M a wl)).elim
  obtain ⟨Q,f⟩ := P.successor
  obtain ⟨ll,_,ww⟩ := P.rotation Q f none no l h w lh wl
  obtain ⟨F,smallL⟩ := boundedHigh no lh P.cut
  have r : RichIn M (fun x ↦ P.W x ∧ Q.forward.L x) (fun x ↦ P.L x ∧ Q.forward.H x) :=
    (wl.restrict (fun _ p ↦ p.1)).avoid (ll.subset (by
      rintro x ⟨lx,n⟩
      exact ⟨lx,fun hx ↦ n ⟨lx,hx⟩⟩))
  obtain ⟨G,smallW⟩ := boundedHigh no r
    (fun x y hx hy ↦ Q.forward.cut x y hx.2 hy.2)
  -- All sufficiently high points now lie in H. A block cannot
  -- contain a high neighbour of both signs at one of its own points.
  let T := F ∪ G ∪ ww.toFinset
  have all (y) (t : ∀ x ∈ T, Red (M.L x y) ∨ M.L x y = 3) : P.H y := by
    rcases P.cover y with a | b | c
    · exact (smallL y a (fun x e ↦ t x (by simp [T,e]))).elim
    · exact b
    have yl : Q.forward.L y := by
      by_contra n
      have s := ww.mem_toFinset.mpr ⟨c,n⟩
      have z := t y (Finset.mem_union_right _ s)
      rw [M.L_self] at z
      unfold Red at z
      omega
    exact (smallW y ⟨c,yl⟩ (fun x e ↦ t x (by simp [T,e]))).elim
  obtain ⟨root⟩ := ‹Nonempty X›
  obtain ⟨x,_,tx⟩ := extreme M (.inl rfl) (.inl rfl) root T
  obtain ⟨a,ra,absent⟩ := P.high x (all x tx)
  obtain ⟨y,xy,ty⟩ := extreme M ra (.inl rfl) x T
  exact absent y (all y ty) xy

end Partition

theorem commute (a b c : ℕ) (ha : a < code.k) (hb : b < code.k) (hc : c < code.k)
    (h : code.cyc a b c = true) : code.cyc b a c = true := by
  have comm : ∀ i j k : Fin 5, code.cyc i j k = true → code.cyc j i k = true := by
    decide +kernel
  exact comm ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩ h

/-- Transposition preserves the table of this algebra. -/
def transposeRep : code.Rep X where
  L x y := M.L y x
  lt x y := M.lt y x
  eq_zero_iff x y := (M.eq_zero_iff y x).trans eq_comm
  cyc x y z := commute _ _ _ (M.lt _ _) (M.lt _ _) (M.lt _ _) (M.cyc y x z)
  wit x y a b ha hb ok := by
    obtain ⟨z,p,q⟩ := M.wit y x b a hb ha (commute _ _ _ ha hb (M.lt _ _) ok)
    exact ⟨z,q,p⟩

private theorem transposeRed (x y : X) :
    Red ((transposeRep M).L x y) ↔ Red (M.L x y) :=
  ⟨reverseRed M,reverseRed M⟩

private theorem transposeBlock (a : Block M A) : Block (transposeRep M) A := by
  intro x ax
  obtain ⟨d,rd,n⟩ := a x ax
  refine ⟨code.conv d,?_,fun y ay e ↦ n y ay ?_⟩
  · rcases rd with rfl | rfl <;> first | left; decide | right; decide
  · change M.L y x = code.conv d at e
    rw [M.L_conv sound.lawful y x,e]
    rcases rd with rfl | rfl <;> decide

theorem nestedOrBiclique [Nonempty X] : Nested M ∨ Biclique M := by
  classical
  by_contra! n
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w spec _ using returns M root (.inl rfl) (.inl rfl)
  obtain ⟨P,_⟩ := frameOfReturns M l h w spec
  have wl : RichIn M P.W P.L := by
    intro F
    obtain ⟨x,lx,eq⟩ := P.frequent F
    refine ⟨x,fun e ↦ ?_,lx,fun y hy wy ↦ by rw [eq y hy]; exact P.fw y wy⟩
    have t := (eq x e).trans (P.fl x lx)
    rw [M.L_self] at t
    have := P.blue
    omega
  rcases P.blue with e | e
  · let R : Partition M := ⟨P.L,P.H,P.W,P.cover,by rw [← e]; exact P.cut,
      P.low,P.high,P.wall⟩
    exact R.obstruction n.1 n.2 P.richL P.richH P.richW wl
  · let N := transposeRep M
    have cut (x y) (hx : P.H x) (ly : P.L y) (xy : N.L x y = 3) : False :=
      P.cut x y hx ly ((flip M (.inl rfl) (x := y) (y := x) xy).trans e.symm)
    let R : Partition N := ⟨P.L,P.H,P.W,P.cover,cut,transposeBlock M P.low,
      transposeBlock M P.high,transposeBlock M P.wall⟩
    have t {A} : Rich N A ↔ Rich M A := by simp only [Rich,N,transposeRed]
    have u {A B} : RichIn N A B ↔ RichIn M A B := by simp only [RichIn,N,transposeRed]
    have notNest : ¬ Nested N := by simpa only [Nested,t,u] using n.1
    have notBic : ¬ Biclique N := by simpa only [Biclique,N,transposeRed] using n.2
    exact R.obstruction notNest notBic (t.mpr P.richL) (t.mpr P.richH)
      (t.mpr P.richW) (u.mpr wl)

theorem catalogNestedOrBiclique {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    Nested R ∨ Biclique R := by
  have : Nonempty X := ⟨root⟩
  exact nestedOrBiclique _

end RACatalog.S0N2.RA79
