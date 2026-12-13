/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ThinLimits

/-! # Centres prescribed by an adjacent low and high limit -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C : X → Prop} {b : ℕ}

/-- Arbitrarily accurate realizations at the low (4) or high (3) end. -/
def EndLimit (M : code.Rep X) (A : X → Prop) (b : ℕ) :=
  ∀ F : Finset X, ∃ z ∉ F, ∀ x ∈ F,
    (A x ↔ Red (M.L x z)) ∧ (Red (M.L x z) ∨ M.L x z = b)

theorem EndLimit.limit (a : EndLimit M A b) : Limit M A := by
  intro F
  obtain ⟨z,o,p⟩ := a F
  exact ⟨z,o,fun x m ↦ (p x m).1⟩

private theorem endAt (M : code.Rep X) (blue : b = 3 ∨ b = 4) (x : X) :
    ∃ B, EndLimit M B b ∧ B x := by
  classical
  choose z hit side using extreme M (.inl rfl) blue x
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨B,_,e⟩ := cluster (fun F y ↦ Red (M.L y (z F))) U
  refine ⟨B,fun F ↦ ?_,?_⟩
  · have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    obtain ⟨G,s,g⟩ := (sub.and (e F)).exists
    refine ⟨z G,fun m ↦ ?_,fun y h ↦ ⟨g y h,side G y (s h)⟩⟩
    have := side G _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  obtain ⟨G,g⟩ := (e {x}).exists
  exact (g x (by simp)).mpr (.inl (hit G))

/-- Both ends have a neighbour at each limit. -/
theorem Limit.endNeighbour (a : Limit M A) (fin : Set.Finite {B | Limit M B})
    (blue : b = 3 ∨ b = 4) : ∃ B, EndLimit M B b ∧ From M A B := by
  classical
  let I := {B | EndLimit M B b}
  have fi : Set.Finite I := fin.subset (fun _ h ↦ EndLimit.limit h)
  let := fi.fintype
  by_contra no
  have bad (i : ↥I) : ¬ From M A i.val := fun h ↦ no ⟨_,i.property,h⟩
  unfold From at bad
  push Not at bad
  choose F fail using bad
  obtain ⟨x,o,e⟩ := a (Finset.univ.biUnion F)
  obtain ⟨B,h,p⟩ := endAt M blue x
  let i : ↥I := ⟨B,h⟩
  have sub : F i ⊆ Finset.univ.biUnion F := fun _ m ↦
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩
  obtain ⟨y,m,r⟩ := fail i x (fun m ↦ o (sub m)) p
  have := e y (sub m)
  tauto

/-- For a sufficiently accurate realization of B, almost all of B is
red to it. An infinite set of exceptions would realize a neighbour of B
whose support omits that realization. -/
private theorem almostRed (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {C | Limit M C}) :
    Forces M B (fun h ↦ Set.Finite {w | B w ∧ ¬ Red (M.L h w)}) := by
  classical
  let I := {C | From M C B}
  have fi : Set.Finite I := fin.subset (fun _ h ↦ From.limit h)
  let := fi.fintype
  choose F test using fun i : ↥I ↦ i.property.reciprocal free (fun _ h ↦ h)
  refine ⟨Finset.univ.biUnion F,fun h o e ↦ ?_⟩
  by_contra inf
  obtain ⟨C,c⟩ := fromInfinite M inf
  have adj : From M C B := by
    intro G
    obtain ⟨w,m,r,f⟩ := c G
    exact ⟨w,m,r.1,f⟩
  let i : ↥I := ⟨C,adj⟩
  have sub : F i ⊆ Finset.univ.biUnion F := fun _ m ↦
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩
  have ch : C h := test i h (fun m ↦ o (sub m)) (fun t m ↦ e t (sub m))
  obtain ⟨w,_,r,f⟩ := c {h}
  exact r.2 ((f h (by simp)).mp ch)

private theorem fixedEnd (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {C | Limit M C}) (adj : From M A B) (high : EndLimit M B b)
    (F : Finset X) :
    ∃ h, A h ∧ Set.Finite {w | B w ∧ ¬ Red (M.L h w)} ∧
      ∀ x ∈ F, (B x ↔ Red (M.L x h)) ∧ (Red (M.L x h) ∨ M.L x h = b) := by
  classical
  obtain ⟨D,d⟩ := adj.reciprocal free (fun _ h ↦ h)
  obtain ⟨E,e⟩ := almostRed (B := B) free fin
  obtain ⟨h,o,p⟩ := high (D ∪ E ∪ F)
  have get (G : Finset X) (s : G ⊆ D ∪ E ∪ F) :=
    And.intro (show h ∉ G from fun m ↦ o (s m))
      (show ∀ x ∈ G, B x ↔ Red (M.L x h) from fun x m ↦ (p x (s m)).1)
  exact ⟨h,(get D (by intro x m; simp [m])).elim (d h),
    (get E (by intro x m; simp [m])).elim (e h),fun x m ↦ p x (Finset.mem_union_right _ m)⟩

private def MatchesEnds (M : code.Rep X) (A B : X → Prop) (x l h : X) :=
  (A x ↔ Red (M.L x l)) ∧ (B x ↔ Red (M.L x h))

/-- Fix the end opposite the desired centre, then put the other end
beyond the finitely many exceptions for the fixed point. -/
private theorem avoidEnd (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {C | Limit M C}) (low : EndLimit M A 4) (high : EndLimit M B 3)
    (adj : From M A B) (first : Bool) (F : Finset X) :
    ∃ l h w, Return M F l h w ∧ (if first then ¬ B w else ¬ A w) ∧
      ∀ x ∈ F, MatchesEnds M A B x l h := by
  classical
  cases first
  · obtain ⟨l,bl,s,p⟩ := fixedEnd free fin ((contact free low.limit high.limit).mp adj) low F
    obtain ⟨h,_,q⟩ := high (insert l (s.toFinset ∪ F))
    have r := (q l (Finset.mem_insert_self _ _)).1.mp bl
    obtain ⟨w,u,d⟩ := middle M (.inl rfl) (reverseRed M r)
    have t := fun x (m : x ∈ F) ↦ q x (Finset.mem_insert_of_mem (Finset.mem_union_right _ m))
    refine ⟨l,h,w,⟨r,u,d,fun x m ↦ (p x m).2,fun x m ↦ (t x m).2⟩,?_,
      fun x m ↦ ⟨(p x m).1,(t x m).1⟩⟩
    change ¬ A w
    intro a
    have m := s.mem_toFinset.mpr (show A w ∧ ¬ Red (M.L l w) from
      ⟨a,fun e ↦ rb (reverseRed M e) (.inl d) rfl⟩)
    have v := (q w (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).2
    rw [flip M (.inl rfl) u] at v
    unfold Red at v
    omega
  obtain ⟨h,ah,s,q⟩ := fixedEnd free fin adj high F
  obtain ⟨l,_,p⟩ := low (insert h (s.toFinset ∪ F))
  have r := (p h (Finset.mem_insert_self _ _)).1.mp ah
  obtain ⟨w,u,d⟩ := middle M (.inl rfl) r
  have t := fun x (m : x ∈ F) ↦ p x (Finset.mem_insert_of_mem (Finset.mem_union_right _ m))
  refine ⟨l,h,w,⟨reverseRed M r,u,d,fun x m ↦ (t x m).2,fun x m ↦ (q x m).2⟩,?_,
    fun x m ↦ ⟨(t x m).1,(q x m).1⟩⟩
  change ¬ B w
  intro a
  have m := s.mem_toFinset.mpr (show B w ∧ ¬ Red (M.L h w) from
    ⟨a,fun e ↦ rb e (.inl u) rfl⟩)
  have v := (p w (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))).2
  rw [d] at v
  unfold Red at v
  omega

private def Samples (M : code.Rep X) (A B C : X → Prop) (x l h w : X) :=
  MatchesEnds M A B x l h ∧ (C x ↔ Red (M.L x w))

/-- The blue order between the exclusive parts of the two ends. -/
def OrderedEnds (M : code.Rep X) (A B C : X → Prop) :=
  ∀ u y, ¬ B u → ¬ C u → ¬ A y → ¬ C y → M.L y u ≠ 3

/-- The two supports are realized together by non-red pairs on
arbitrarily large tests. -/
def Holes (M : code.Rep X) (A C : X → Prop) :=
  ∀ F : Finset X, ∃ x ∉ F, ∃ y ∉ F, ¬ Red (M.L x y) ∧
    (∀ t ∈ F, A t ↔ Red (M.L t x)) ∧ ∀ t ∈ F, C t ↔ Red (M.L t y)

/-- The middle can be realized between any two points belonging to
the exclusive sides of the opposite ends. -/
def Sampling (M : code.Rep X) (A B C : X → Prop) (first : Bool) :=
  (∀ u v, ¬ B u → ¬ C u → ¬ A v → ¬ C v →
      From M C (fun w ↦ M.L u w = 3 ∧ M.L w v = 3)) ∧
      (∀ x, A x → B x → ¬ C x) ∧ OrderedEnds M A B C ∧
      Holes M (if first then A else B) C ∧
      (if first then Centre M A B C else Centre M B A C)

/-- The pattern argument needs only simultaneous samples avoiding
the proposed leaf. The construction of such samples is separate. -/
theorem sampledOfSupply (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (first : Bool) (samples : ∀ F : Finset X, ∃ l h w, Return M F l h w ∧
      (if first then ¬ B w else ¬ A w) ∧ ∀ x ∈ F,
        ((A x ↔ Red (M.L x l)) ∧ (B x ↔ Red (M.L x h))) ∧ (C x ↔ Red (M.L x w))) :
    Sampling M A B C first := by
  classical
  let T (_ _ w : X) := if first then ¬ B w else ¬ A w
  have supply (F : Finset X) : ∃ l h w, Return M F l h w ∧ T l h w ∧
      ∀ x ∈ F, Samples M A B C x l h w := samples F
  have outside {F : Finset X} {l h w} (r : Return M F l h w) : l ∉ F ∧ h ∉ F ∧ w ∉ F := by
    refine ⟨fun m ↦ ?_,fun m ↦ ?_,fun m ↦ ?_⟩
    · have := r.low _ m
      rw [M.L_self] at this
      unfold Red at this
      omega
    · have := r.high _ m
      rw [M.L_self] at this
      unfold Red at this
      omega
    have := r.low _ m
    rw [r.down] at this
    unfold Red at this
    omega
  refine ⟨?_,fun x ↦ ?_,?_,?_,?_⟩
  · intro u v bu cu av cv F
    let G := insert u (insert v F)
    obtain ⟨l,h,w,r,_,s⟩ := supply G
    have m : u ∈ G := by simp [G]
    have n : v ∈ G := by simp [G]
    have wo := (outside r).2.2
    refine ⟨w,fun z ↦ wo (by simp [G,z]),⟨?_,?_⟩,fun x z ↦ (s x (by simp [G,z])).2⟩
    · have p := mt (s u m).2.mpr cu
      have q := mt (r.sides m).2 (mt (s u m).1.2.mpr bu)
      have nz := mt (M.eq_zero_iff u w).mp (show u ≠ w from fun e ↦ wo (e ▸ m))
      have lt : M.L u w < 5 := M.lt _ _
      unfold Red at p
      omega
    have p := mt (s v n).2.mpr cv
    have q := mt (r.sides n).1 (mt (s v n).1.1.mpr av)
    have nz := mt (M.eq_zero_iff v w).mp (show v ≠ w from fun e ↦ wo (e ▸ n))
    have lt : M.L v w < 5 := M.lt _ _
    unfold Red at p
    exact flip M (b := 4) (.inr rfl) (by omega)
  · obtain ⟨G,u,test⟩ := noTripleContact M {x}
    obtain ⟨l,h,w,r,_,s⟩ := supply G
    have m := Finset.mem_singleton_self x
    obtain ⟨⟨a,b⟩,c⟩ := s x (u m)
    rw [a,b,c]
    exact test l h w r x m
  · intro u y bu cu ay cy bad
    obtain ⟨l,h,w,r,_,s⟩ := supply {u,y}
    have m : u ∈ ({u,y} : Finset X) := by simp
    have n : y ∈ ({u,y} : Finset X) := by simp
    have uw : M.L u w = 3 := by
      have p := mt (s u m).2.mpr cu
      have q := mt (r.sides m).2 (mt (s u m).1.2.mpr bu)
      have nz := mt (M.eq_zero_iff u w).mp (show u ≠ w from fun e ↦
        (outside r).2.2 (e ▸ m))
      have lt : M.L u w < 5 := M.lt _ _
      unfold Red at p
      omega
    exact ay ((s y n).1.1.mpr ((r.sides n).1
      (step M (.inl rfl) bad uw (mt (s y n).2.mpr cy))))
  · intro F
    obtain ⟨l,h,w,r,_,s⟩ := supply F
    obtain ⟨lo,hi,wo⟩ := outside r
    cases first
    · exact ⟨_,hi,_,wo,fun p ↦ rb p (.inl r.up) rfl,
        fun t m ↦ (s t m).1.2,fun t m ↦ (s t m).2⟩
    exact ⟨_,lo,_,wo,fun p ↦ rb (reverseRed M p) (.inl r.down) rfl,
      fun t m ↦ (s t m).1.1,fun t m ↦ (s t m).2⟩
  have cover (x) : A x ∨ B x ∨ C x := by
    obtain ⟨l,h,w,r,_,s⟩ := supply {x}
    have m := Finset.mem_singleton_self x
    obtain ⟨⟨a,b⟩,c⟩ := s x m
    rw [a,b,c]
    have ⟨u,v⟩ := r.sides m
    have lt : M.L x w < 5 := M.lt _ _
    have nz := mt (M.eq_zero_iff x w).mp (show x ≠ w from fun e ↦ (outside r).2.2 (e ▸ m))
    unfold Red at *
    omega
  have rows (F : Finset X) :
      ∃ l ∉ F, ∃ h ∉ F, ∃ w ∉ F, (∀ x ∈ F, Samples M A B C x l h w) ∧
        ¬ A l ∧ ¬ B h ∧ ¬ C w ∧ A h ∧ B l ∧
        (if first then A w ∧ C l ∧ ¬ B w ∧ ¬ C h else B w ∧ C h ∧ ¬ A w ∧ ¬ C l) := by
    obtain ⟨p,d,g,t,chain,f,sym,dt⟩ := returnPatterns M free T _ supply F
    obtain ⟨r,n,s⟩ := g 0
    obtain ⟨lo,hi,wo⟩ := outside r
    have rel (j) : (A (p j 0) ↔ Red (d j 0).val) ∧ (B (p j 0) ↔ Red (d j 1).val) ∧
        (C (p j 0) ↔ Red (d j 2).val) := by
      rw [← f _ _ 0 1 (by decide),← f _ 1 0 1 (by decide),← f _ 2 0 1 (by decide)]
      obtain ⟨⟨a,b⟩,c⟩ := t 0 1 (by decide) j
      exact ⟨a,b,c⟩
    have self (i) : ¬ Red (d i i).val := by
      obtain ⟨b,k,f'⟩ := chain i
      rw [← f _ _ 0 1 (by decide),f' _ _ (by decide)]
      exact fun r ↦ rb r k rfl
    refine ⟨_,lo,_,hi,_,wo,s,mt (rel 0).1.mp (self 0),mt (rel 1).2.1.mp (self 1),
      mt (rel 2).2.2.mp (self 2),?_⟩
    unfold T at n
    rw [(rel 1).1,(rel 0).2.1,(rel 2).1,(rel 2).2.1,(rel 0).2.2,(rel 1).2.2,
      sym 1 0,sym 2 0,sym 2 1]
    rw [(rel 2).1,(rel 2).2.1,sym 2 0,sym 2 1] at n
    cases first <;> simp only [Bool.false_eq_true,↓reduceIte] at n ⊢ <;>
      unfold TwoRedPairs at dt <;> tauto
  cases first
  · refine ⟨fun x ↦ by specialize cover x; tauto,?_,?_,?_⟩ <;> intro F <;>
      obtain ⟨l,o,h,p,w,q,s,a,b,c,u,v,i,j,k,d⟩ := rows F
    · exact ⟨_,p,⟨b,u,j⟩,fun x m ↦ (s x m).1.2⟩
    · exact ⟨_,o,⟨v,a,d⟩,fun x m ↦ (s x m).1.1⟩
    exact ⟨_,q,⟨i,k,c⟩,fun x m ↦ (s x m).2⟩
  refine ⟨cover,?_,?_,?_⟩ <;> intro F <;>
    obtain ⟨l,o,h,p,w,q,s,a,b,c,u,v,i,j,k,d⟩ := rows F
  · exact ⟨_,o,⟨a,v,j⟩,fun x m ↦ (s x m).1.1⟩
  · exact ⟨_,p,⟨u,b,d⟩,fun x m ↦ (s x m).1.2⟩
  exact ⟨_,q,⟨i,k,c⟩,fun x m ↦ (s x m).2⟩

theorem sampledCentre (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {C | Limit M C}) (low : EndLimit M A 4) (high : EndLimit M B 3)
    (adj : From M A B) (first : Bool) :
    ∃ C, (∀ u v, ¬ B u → ¬ C u → ¬ A v → ¬ C v →
      From M C (fun w ↦ M.L u w = 3 ∧ M.L w v = 3)) ∧
      (∀ x, A x → B x → ¬ C x) ∧ OrderedEnds M A B C ∧
      Holes M (if first then A else B) C ∧
      (if first then Centre M A B C else Centre M B A C) := by
  classical
  choose l h w r n s using avoidEnd free fin low high adj first
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨C,_,e⟩ := cluster (fun F x ↦ Red (M.L x (w F))) U
  let T (_ _ w : X) := if first then ¬ B w else ¬ A w
  have supply (F : Finset X) : ∃ l h w, Return M F l h w ∧ T l h w ∧
      ∀ x ∈ F, Samples M A B C x l h w := by
    have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    obtain ⟨G,u,g⟩ := (sub.and (e F)).exists
    exact ⟨_,_,_,⟨(r G).edge,(r G).up,(r G).down,fun x m ↦ (r G).low x (u m),
      fun x m ↦ (r G).high x (u m)⟩,n G,fun x m ↦ ⟨s G x (u m),g x m⟩⟩
  exact ⟨C,sampledOfSupply free first supply⟩

theorem chooseCentre (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {C | Limit M C}) (low : EndLimit M A 4) (high : EndLimit M B 3)
    (adj : From M A B) (first : Bool) :
    ∃ C, (∀ x, A x → B x → ¬ C x) ∧ OrderedEnds M A B C ∧
      Holes M (if first then A else B) C ∧
      (if first then Centre M A B C else Centre M B A C) := by
  obtain ⟨C,_,c⟩ := sampledCentre free fin low high adj first
  exact ⟨C,c⟩

theorem Centre.ne (c : Centre M A B C) : B ≠ C := by
  rintro rfl
  obtain ⟨x,_⟩ := c.left ∅
  let : Nonempty X := ⟨x⟩
  exact noCofiniteCover M ∅ (fun t _ ↦ by simpa using c.cover t) c.centre.block c.left.block

theorem Centre.adjacent (c : Centre M A B C) : From M A C := by
  intro F
  obtain ⟨z,o,p,e⟩ := c.centre F
  exact ⟨z,o,p.2.2,e⟩

theorem Centre.missing (c : Centre M A B C) (free : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ¬ From M B C := by
  intro h
  obtain ⟨F,test⟩ := ((contact free h.limit c.right.limit).mp h).reciprocal free (fun _ t ↦ t)
  obtain ⟨z,o,p,e⟩ := c.left F
  exact p.2.2 (test z o e)

/-- Each end is the centre of a return with the other as a leaf.
The two additional leaves are distinct. -/
theorem EndLimit.twoCentres (low : EndLimit M A 4) (high : EndLimit M B 3)
    (adj : From M A B) (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {C | Limit M C}) :
    ∃ C D, Centre M A B C ∧ Centre M B A D ∧ C ≠ D ∧
      (∀ x, A x → B x → ¬ C x) ∧ (∀ x, A x → B x → ¬ D x) := by
  obtain ⟨C,p,_,_,c⟩ := chooseCentre free fin low high adj true
  obtain ⟨D,q,_,_,d⟩ := chooseCentre free fin low high adj false
  change Centre M A B C at c
  change Centre M B A D at d
  exact ⟨C,D,c,d,fun eq ↦ c.missing free (eq.symm ▸ d.adjacent),p,q⟩

/-- In particular no end can have degree one. -/
theorem EndLimit.twoNeighbours (a : EndLimit M A b) (blue : b = 3 ∨ b = 4)
    (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : Set.Finite {C | Limit M C}) :
    ∃ B C, Limit M B ∧ Limit M C ∧ B ≠ C ∧ From M A B ∧ From M A C ∧ ¬ From M B C := by
  rcases blue with rfl|rfl
  · obtain ⟨B,h,r⟩ := a.limit.endNeighbour fin (.inr rfl)
    obtain ⟨_,_,_,d,_⟩ := h.twoCentres a ((contact free r.limit h.limit).mp r) free fin
    exact ⟨_,_,h.limit,d.right.limit,d.ne,r,d.adjacent,d.missing free⟩
  obtain ⟨B,h,r⟩ := a.limit.endNeighbour fin (.inl rfl)
  obtain ⟨_,_,c,_⟩ := a.twoCentres h r free fin
  exact ⟨_,_,h.limit,c.right.limit,c.ne,r,c.adjacent,c.missing free⟩

end RACatalog.S0N2.RA79.PageCover
