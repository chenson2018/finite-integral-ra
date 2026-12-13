/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MiddleLimits

/-! # A fixed middle class for each extreme point and each red sign -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X ι : Type*} {M : code.Rep X} {G : Finset X} {b d e : ℕ}
  {S T : X → Prop} {x y w s t : X}

/-- A return in either orientation with one end fixed, the other
arbitrarily far out, and a prescribed red direction between them. -/
theorem directedReturn (k : Blue b) (r : Red e) (hi : Extreme M G b x) (D : Finset X) :
    ∃ y w, M.L x y = e ∧ Extreme M D (7 - b) y ∧ M.L x w = b ∧ M.L w y = b ∧
      ∃ l h, Return M G l h w := by
  classical
  obtain ⟨y,xy,lo⟩ := extreme M r (br k) x (G ∪ D)
  have red : Red (M.L x y) := xy.symm ▸ r
  obtain ⟨w,a,c⟩ := middle M k red
  refine ⟨y,w,xy,fun z m ↦ lo z (Finset.mem_union_right _ m),a,c,?_⟩
  have low : Extreme M G (7 - b) y := fun z m ↦ lo z (Finset.mem_union_left _ m)
  rcases k with rfl|rfl
  · exact ⟨y,x,reverseRed M red,a,c,low,hi⟩
  exact ⟨x,y,red,flip M (.inr rfl) c,flip M (.inr rfl) a,hi,low⟩

/-- On the same side no point beyond the class can precede x.
On the opposite side an entire red direction from x is absent. -/
def Allows (M : code.Rep X) (G : Finset X) (b e : ℕ) (x : X) (S : X → Prop) :=
  (∀ s, Beyond M G b S s → s ≠ x ∧ M.L s x ≠ b) ∧
  (∀ t, Beyond M G (7 - b) S t → M.L x t ≠ e)

theorem allows (k : Blue b) (r : Red e)
    (many : ∀ D : Finset X, ∃ y w, M.L x y = e ∧ Extreme M D (7 - b) y ∧
      M.L x w = b ∧ M.L w y = b ∧ S w ∧ ∃ l h, Return M G l h w) :
    Allows M G b e x S := by
  constructor
  · intro s p
    obtain ⟨_,w,_,_,xw,_,m,l,h,a⟩ := many ∅
    have ws := p.2 l h w a m
    refine ⟨?_,fun sx ↦ tri k sx xw ws⟩
    rintro rfl
    rw [flip M k xw] at ws
    unfold Blue at k
    omega
  intro t p xt
  obtain ⟨y,w,xy,lo,_,wy,m,l,h,a⟩ := many {t}
  have wt := p.2 l h w a m
  have tw := flip M (br k) wt
  rw [bd k] at tw
  have nr := comparable M r xt xy
  have eq := (lo t (Finset.mem_singleton_self _)).resolve_left nr
  have := step M k tw wy nr
  unfold Blue at k
  omega

/-- No assumption about how the finite cover of middles was obtained. -/
theorem chooseMiddle (k : Blue b) (r : Red e) (hi : Extreme M G b x)
    (F : Finset ι) (C : ι → X → Prop)
    (cover : ∀ l h w, Return M G l h w → ∃ i ∈ F, C i w) :
    ∃ i ∈ F, Allows M G b e x (C i) := by
  classical
  by_contra! no
  have test (i : ↥F) : ∃ D : Finset X, ∀ y w, M.L x y = e → Extreme M D (7 - b) y →
      M.L x w = b → M.L w y = b → C i w → ∀ l h, ¬ Return M G l h w := by
    by_contra! bad
    exact no i i.property (allows k r bad)
  choose D bad using test
  obtain ⟨y,w,xy,lo,xw,wy,l,h,a⟩ := directedReturn k r hi (Finset.univ.biUnion D)
  obtain ⟨i,m,g⟩ := cover l h w a
  exact bad ⟨i,m⟩ y w xy
    (fun z u ↦ lo z (Finset.mem_biUnion.mpr ⟨⟨i,m⟩,Finset.mem_univ _,u⟩)) xw wy g l h a

theorem Split.transfer (a : Split M G S T) (k : Blue b)
    (hi : Extreme M G b x) (p : Beyond M G b S s) (q : Beyond M G (7 - b) T t)
    (xt : Red (M.L x t)) : s ≠ x ∧ M.L s x ≠ b := by
  classical
  let C (i : Bool) := if i then S else T
  obtain ⟨i,_,u⟩ := chooseMiddle k xt hi Finset.univ C (by
    intro l h w ret
    rcases a.cover ret with m|m
    · exact ⟨true,Finset.mem_univ _,m⟩
    exact ⟨false,Finset.mem_univ _,m⟩)
  cases i
  · exact (u.2 t q rfl).elim
  exact u.1 s p

/-- The same edge works simultaneously on both signed neighbourhoods
of a middle page, at both ends. The test is independent of x and e. -/
theorem Family.signed [Nonempty X] {F : Finset ι} {u v : ι → X} (a : Family M d F u v) :
    ∃ G : Finset X, ∀ b, Blue b → ∀ x, Extreme M G b x → ∀ e, Red e →
      ∃ i ∈ F, ∀ z, EitherSide M d (u i) (v i) z →
        (Extreme M G b z → z ≠ x ∧ M.L z x ≠ b) ∧
        (Extreme M G (7 - b) z → M.L x z ≠ e) := by
  classical
  obtain ⟨G,g⟩ := window M (F.image u ∪ F.image v)
  refine ⟨G,fun b k x hi e r ↦ ?_⟩
  obtain ⟨i,m,p⟩ := chooseMiddle k r hi F (fun i ↦ OnPage M d (u i) (v i))
    (fun _ _ w _ ↦ a.cover w)
  refine ⟨i,m,fun z s ↦ ?_⟩
  have beyond (j : ℕ) (c : Blue j) (t : Extreme M G j z) :
      Beyond M G j (OnPage M d (u i) (v i)) z :=
    ⟨t,fun _ _ _ ret q ↦ g.pageBound a.red
      (Finset.mem_union_left _ (Finset.mem_image_of_mem u m))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem v m)) ret q s c t⟩
  exact ⟨fun t ↦ p.1 z (beyond _ k t),fun t ↦ p.2 z (beyond _ (br k) t)⟩

end RACatalog.S0N2.RA79.PageCover
