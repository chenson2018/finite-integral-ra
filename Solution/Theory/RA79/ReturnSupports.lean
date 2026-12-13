/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OneSidedLimit

/-! # The three red supports of a return in the absence of a half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop}

/-- Realize the support exactly, with the realizing vertex in D. -/
def From (M : code.Rep X) (A D : X → Prop) :=
  ∀ F : Finset X, ∃ z ∉ F, D z ∧ ∀ x ∈ F, A x ↔ Red (M.L x z)

theorem From.limit (a : From M A D) : Limit M A := by
  intro F
  obtain ⟨z,o,_,e⟩ := a F
  exact ⟨z,o,e⟩

theorem From.rich (a : From M A D) : RichIn M A D := by
  intro F
  obtain ⟨z,o,f,e⟩ := a F
  exact ⟨z,o,f,fun x m ↦ (e x m).mp⟩

theorem From.block (a : From M A D) : Block M A := by
  classical
  choose z _ _ e using a
  exact limitBlock M (f := atTop) z fun x h ↦
    (eventually_ge_atTop {x}).mono fun _ sub ↦ (e _ _ (sub (Finset.mem_singleton_self _))).mp h

/-- The central support A has realizations in both other supports
simultaneously. Each of those two has realizations exclusive to A. -/
structure Centre (M : code.Rep X) (A B C : X → Prop) : Prop where
  cover : ∀ x, A x ∨ B x ∨ C x
  centre : From M A (fun x ↦ ¬ A x ∧ B x ∧ C x)
  left : From M B (fun x ↦ A x ∧ ¬ B x ∧ ¬ C x)
  right : From M C (fun x ↦ A x ∧ ¬ B x ∧ ¬ C x)

private def Sample (M : code.Rep X) (P : Fin 3 → X → Prop) (x l h w : X) :=
  (P 0 x ↔ Red (M.L x l)) ∧ (P 1 x ↔ Red (M.L x h)) ∧ (P 2 x ↔ Red (M.L x w))

private theorem supports (M : code.Rep X) [Nonempty X] :
    ∃ P, ∀ F : Finset X, ∃ l h w, Return M F l h w ∧ ∀ x ∈ F, Sample M P x l h w := by
  classical
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w r _ using fun F ↦ returns M root (.inl rfl) (.inl rfl) F
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let S (z : Finset X → X) (x : X) := ∀ᶠ D in f, Red (M.L x (z D))
  have agree (z x) : ∀ᶠ D in f, S z x ↔ Red (M.L x (z D)) := by
    by_cases e : S z x
    · exact (show ∀ᶠ D in f, Red (M.L x (z D)) from e).mono fun _ a ↦ iff_of_true e a
    have n : ∀ᶠ D in f, ¬ Red (M.L x (z D)) :=
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp e)
    exact n.mono fun _ a ↦ iff_of_false e a
  let P (i : Fin 3) := if i = 0 then S l else if i = 1 then S h else S w
  refine ⟨P,fun F ↦ ?_⟩
  have sub : ∀ᶠ D in f, F ⊆ D := (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  have all : ∀ᶠ D in f, ∀ x ∈ F, Sample M P x (l D) (h D) (w D) :=
    (eventually_all_finset F).mpr fun x _ ↦ (agree l x).and ((agree h x).and (agree w x))
  obtain ⟨D,s,a⟩ := (sub.and all).exists
  exact ⟨_,_,_,⟨(r D).edge,(r D).up,(r D).down,
    fun _ m ↦ (r D).low _ (s m),fun _ m ↦ (r D).high _ (s m)⟩,a⟩

private theorem out {F : Finset X} {l h w} (r : Return M F l h w) :
    l ∉ F ∧ h ∉ F ∧ w ∉ F := by
  refine ⟨fun m ↦ ?_,fun m ↦ ?_,fun m ↦ ?_⟩
  · have := r.low _ m
    rw [M.L_self] at this
    unfold Red at this
    omega
  · have := r.high _ m
    rw [M.L_self] at this
    unfold Red at this
    omega
  have := r.high _ m
  rw [flip M (.inl rfl) r.up] at this
  unfold Red at this
  omega

private def At (M : code.Rep X) (F : Finset X) (A B C : X → Prop) :=
  ∃ a ∉ F, ∃ b ∉ F, ∃ c ∉ F,
    (¬ A a ∧ B a ∧ C a) ∧ (A b ∧ ¬ B b ∧ ¬ C b) ∧ (A c ∧ ¬ B c ∧ ¬ C c) ∧
    ∀ t ∈ F, (A t ↔ Red (M.L t a)) ∧ (B t ↔ Red (M.L t b)) ∧ (C t ↔ Red (M.L t c))

private theorem At.small {F G : Finset X} (a : At M G A B C) (s : F ⊆ G) :
    At M F A B C := by
  obtain ⟨x,o,y,p,z,q,i,j,k,e⟩ := a
  exact ⟨x,mt (@s x) o,y,mt (@s y) p,z,mt (@s z) q,i,j,k,fun t m ↦ e t (s m)⟩

private theorem atTest (free : ∀ x y a b, ¬ HalfGraph M x y a b)
    {P : Fin 3 → X → Prop}
    (supply : ∀ F : Finset X, ∃ l h w, Return M F l h w ∧ ∀ x ∈ F, Sample M P x l h w)
    (F : Finset X) :
    At M F (P 0) (P 1) (P 2) ∨ At M F (P 1) (P 0) (P 2) ∨ At M F (P 2) (P 0) (P 1) := by
  obtain ⟨p,d,g,t,chain,e,sym,dt⟩ := returnPatterns M free (fun _ _ _ ↦ True)
    (Sample M P) (by
      intro D
      obtain ⟨l,h,w,r,s⟩ := supply D
      exact ⟨l,h,w,r,trivial,s⟩) F
  have rel (i j) : P i (p j 0) ↔ Red (d j i).val := by
    rw [← e _ _ 0 1 (by decide)]
    have a := t 0 1 (by decide) j
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact a.1
    · exact a.2.1
    exact a.2.2
  have self (i) : ¬ P i (p i 0) := by
    obtain ⟨b,k,f⟩ := chain i
    rw [rel,← e _ _ 0 1 (by decide),f _ _ (by decide)]
    exact fun r ↦ rb r k rfl
  obtain ⟨r,_,agree⟩ := g 0
  obtain ⟨lo,hi,wo⟩ := out r
  rcases dt with ⟨lh,hw,lw⟩|⟨lh,hw,lw⟩|⟨lh,hw,lw⟩
  · exact .inr (.inr ⟨_,wo,_,lo,_,hi,
      ⟨self 2,(rel 0 2).mpr ((sym 0 2).mp lw),(rel 1 2).mpr ((sym 1 2).mp hw)⟩,
      ⟨(rel 2 0).mpr lw,self 0,mt (rel 1 0).mp lh⟩,
      ⟨(rel 2 1).mpr hw,mt ((rel 0 1).trans (sym 1 0)).mp lh,self 1⟩,
      fun x m ↦ ⟨(agree x m).2.2,(agree x m).1,(agree x m).2.1⟩⟩)
  · exact .inl ⟨_,lo,_,hi,_,wo,⟨self 0,(rel 1 0).mpr lh,(rel 2 0).mpr lw⟩,
      ⟨(rel 0 1).mpr ((sym 0 1).mp lh),self 1,mt (rel 2 1).mp hw⟩,
      ⟨(rel 0 2).mpr ((sym 0 2).mp lw),mt ((rel 1 2).trans (sym 2 1)).mp hw,self 2⟩,
      fun x m ↦ (agree x m)⟩
  exact .inr (.inl ⟨_,hi,_,lo,_,wo,
    ⟨self 1,(rel 0 1).mpr ((sym 0 1).mp lh),(rel 2 1).mpr hw⟩,
    ⟨(rel 1 0).mpr lh,self 0,mt (rel 2 0).mp lw⟩,
    ⟨(rel 1 2).mpr ((sym 1 2).mp hw),mt ((rel 0 2).trans (sym 2 0)).mp lw,self 2⟩,
    fun x m ↦ ⟨(agree x m).2.1,(agree x m).1,(agree x m).2.2⟩⟩)

private theorem ofAt (cover : ∀ x, A x ∨ B x ∨ C x)
    (all : ∀ F : Finset X, At M F A B C) : Centre M A B C := by
  refine ⟨cover,?_,?_,?_⟩ <;> intro F <;>
    obtain ⟨a,o,b,p,c,q,i,j,k,e⟩ := all F
  · exact ⟨a,o,i,fun t m ↦ (e t m).1⟩
  · exact ⟨b,p,j,fun t m ↦ (e t m).2.1⟩
  exact ⟨c,q,k,fun t m ↦ (e t m).2.2⟩

private theorem nonemptyEdges [Nonempty X] (free : ∀ x y a b, ¬ HalfGraph M x y a b)
    {P : Fin 3 → X → Prop}
    (supply : ∀ F : Finset X, ∃ l h w, Return M F l h w ∧ ∀ x ∈ F, Sample M P x l h w) :
    ¬ Independent M (P 0) ∧ ¬ Independent M (P 1) ∧ ¬ Independent M (P 2) := by
  refine ⟨fun n ↦ ?_,fun n ↦ ?_,fun n ↦ ?_⟩
  · obtain ⟨_,_,_,_,h⟩ := halfOfOneSided n (.inr rfl) (by
      intro F
      obtain ⟨l,_,_,r,t⟩ := supply F
      exact ⟨l,fun x m ↦ ⟨(t x m).1,r.low x m⟩⟩)
    exact free _ _ _ _ h
  · obtain ⟨_,_,_,_,h⟩ := halfOfOneSided n (.inl rfl) (by
      intro F
      obtain ⟨_,h,_,r,t⟩ := supply F
      exact ⟨h,fun x m ↦ ⟨(t x m).2.1,r.high x m⟩⟩)
    exact free _ _ _ _ h
  obtain ⟨F,test⟩ := finiteTest M 1
  obtain ⟨l,h,w,r,t⟩ := supply F
  obtain ⟨J,size,all⟩ := test l h w r
  obtain ⟨p,m⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  obtain ⟨u,v,e,b,c⟩ := all p m
  exact n _ _ ((t _ u).2.2.mpr (reverseRed M (.inl c))) ((t _ v).2.2.mpr (.inl b)) (.inl e)

/-- One fixed ordering of the three supports works for all samples. -/
theorem centreOfNoHalf (M : code.Rep X) [Nonempty X]
    (free : ∀ x y a b, ¬ HalfGraph M x y a b) :
    ∃ A B C, Centre M A B C ∧ (∀ x, A x → B x → ¬ C x) ∧
      ¬ Independent M A ∧ ¬ Independent M B ∧ ¬ Independent M C := by
  classical
  obtain ⟨P,f⟩ := supports M
  have cover (x) : P 0 x ∨ P 1 x ∨ P 2 x := by
    obtain ⟨l,h,w,r,t⟩ := f {x}
    have m := Finset.mem_singleton_self x
    have ⟨a,b,c⟩ := t x m
    rw [a,b,c]
    have ⟨u,v⟩ := r.sides m
    have lt : M.L x w < 5 := M.lt _ _
    have nz := mt (M.eq_zero_iff x w).mp (show x ≠ w from fun e ↦ (out r).2.2 (e ▸ m))
    unfold Red at *
    omega
  have miss (x) : P 0 x → P 1 x → ¬ P 2 x := by
    obtain ⟨G,sub,test⟩ := noTripleContact M {x}
    obtain ⟨l,h,w,r,t⟩ := f G
    have m := Finset.mem_singleton_self x
    obtain ⟨a,b,c⟩ := t x (sub m)
    rw [a,b,c]
    exact test l h w r x m
  obtain ⟨a,b,c⟩ := nonemptyEdges free f
  by_cases first : ∀ F, At M F (P 0) (P 1) (P 2)
  · exact ⟨_,_,_,ofAt cover first,miss,a,b,c⟩
  by_cases second : ∀ F, At M F (P 1) (P 0) (P 2)
  · exact ⟨_,_,_,ofAt (fun x ↦ by specialize cover x; tauto) second,
      fun x i j ↦ miss x j i,b,a,c⟩
  push Not at first second
  obtain ⟨E,p⟩ := first
  obtain ⟨D,q⟩ := second
  have third (F) : At M F (P 2) (P 0) (P 1) := by
    rcases atTest free f (E ∪ D ∪ F) with s|s|s
    · exact (p (s.small (by intro x m; simp [m]))).elim
    · exact (q (s.small (by intro x m; simp [m]))).elim
    exact s.small Finset.subset_union_right
  exact ⟨_,_,_,ofAt (fun x ↦ by specialize cover x; tauto) third,
    fun x i j k ↦ miss x j k i,c,a,b⟩

end RACatalog.S0N2.RA79.PageCover
