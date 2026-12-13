/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Spread
import Mathlib.Tactic.Abel
import Mathlib.Order.Zorn
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Recurrent colourings under translation

Given any finite colouring of an abelian group we can choose another
whose finite patterns all occur in the original colouring, and recur
within a bounded set of translates of every position in the new one.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Filter

variable {X C : Type*} [AddCommGroup X]

def Copies (g f : X → C) :=
  ∀ F : Finset X, ∃ t, ∀ x ∈ F, f (x+t) = g x

def Repeats (g : X → C) :=
  ∀ F : Finset X, ∃ D : Finset X, ∀ t, ∃ d ∈ D, ∀ x ∈ F, g (x+(d+t)) = g x

private def Shows (g : X → C) (p : Finset X × (X → C)) :=
  ∃ t, ∀ x ∈ p.1, g (x+t) = p.2 x

private theorem limitPatterns [Finite C] {ι : Type*} (U : Ultrafilter ι) (f : ι → X → C) :
    ∃ g : X → C, (∀ x, ∀ᶠ i in (U : Filter ι), f i x = g x) ∧
      ∀ p, Shows g p → ∀ᶠ i in (U : Filter ι), Shows (f i) p := by
  have pick (x : X) : ∃ c, ∀ᶠ i in (U : Filter ι), f i x = c :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun i ↦ ⟨_,rfl⟩)
  choose g h using pick
  refine ⟨g,h,?_⟩
  rintro p ⟨t,a⟩
  have all : ∀ᶠ i in (U : Filter ι), ∀ x ∈ p.1, f i (x+t) = g (x+t) :=
    (eventually_all_finset p.1).mpr fun x _ ↦ h _
  exact all.mono fun i e ↦ ⟨t,fun x hx ↦ (e x hx).trans (a x hx)⟩

theorem recurrentCopy [Finite C] (f : X → C) :
    ∃ g, Copies g f ∧ Repeats g := by
  classical
  let P := Finset X × (X → C)
  let S : Set (Set P) := {s | ∀ F : Finset P, ↑F ⊆ s →
    ∃ h : X → C, ∀ p ∈ F, ¬ Shows h p}
  let bad (h : X → C) : Set P := {p | ¬ Shows h p}
  have ok (h) : bad h ∈ S := fun _ sub ↦ ⟨h,fun p hp ↦ sub hp⟩
  have bound (c : Set (Set P)) (sub : c ⊆ S) (chain : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    refine ⟨⋃₀ c,?_,fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    have small (F : Finset P) (e : ↑F ⊆ ⋃₀ c) : ∃ s ∈ c, ↑F ⊆ s := by
      induction F using Finset.induction_on with
      | empty => exact ⟨_,ne.choose_spec,by simp⟩
      | @insert a F _ ih =>
        rw [Finset.coe_insert,Set.insert_subset_iff] at e
        obtain ⟨s,hs,mem⟩ := Set.mem_sUnion.mp e.1
        obtain ⟨t,ht,inc⟩ := ih e.2
        obtain ⟨u,hu,i,j⟩ := chain.directedOn s hs t ht
        exact ⟨u,hu,by rw [Finset.coe_insert]; exact Set.insert_subset (i mem) (inc.trans j)⟩
    intro F e
    obtain ⟨s,hs,v⟩ := small F e
    exact sub hs F v
  obtain ⟨m,sub,hm,maxi⟩ := zorn_subset_nonempty S bound _ (ok f)
  choose v hv using fun F : Finset P ↦ hm (F.filter (· ∈ m))
    (fun _ e ↦ (Finset.mem_filter.mp e).2)
  let U := Ultrafilter.of (atTop : Filter (Finset P))
  obtain ⟨g,_,lim⟩ := limitPatterns U v
  have mg : m ⊆ bad g := by
    intro p hp sh
    have ge : ∀ᶠ F in (U : Filter (Finset P)), {p} ⊆ F :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    obtain ⟨F,a,b⟩ := (ge.and (lim p sh)).exists
    exact hv F p (Finset.mem_filter.mpr ⟨a (by simp),hp⟩) b
  have seen (F : Finset X) : Shows g (F,g) := ⟨0,by simp⟩
  refine ⟨g,fun F ↦ by
    change Shows f (F,g)
    exact of_not_not fun n ↦ mg (sub (show (F,g) ∈ bad f from n)) (seen F),?_⟩
  intro F
  by_contra! fail
  choose t ht using fail
  let V := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨h,atPoint,lim'⟩ := limitPatterns V fun D x ↦ g (x+t D)
  have mh : m ⊆ bad h := by
    intro p hp sh
    obtain ⟨D,d,e⟩ := (lim' p sh).exists
    exact mg hp ⟨d+t D,fun x hx ↦ by rw [← add_assoc]; exact e x hx⟩
  obtain ⟨d,e⟩ := of_not_not (show ¬ ¬ Shows h (F,g) from
    fun n ↦ mg (maxi (ok h) mh (show (F,g) ∈ bad h from n)) (seen F))
  -- Keep the actual offset d fixed when passing back to a translate.
  have all : ∀ᶠ D in (V : Filter (Finset X)), ∀ x ∈ F, g ((x+d)+t D) = h (x+d) :=
    (eventually_all_finset F).mpr fun x _ ↦ atPoint _
  have ge : ∀ᶠ D in (V : Filter (Finset X)), {d} ⊆ D :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨D,a,b⟩ := (ge.and all).exists
  obtain ⟨x,hx,n⟩ := ht D d (a (by simp))
  exact n (by rw [← add_assoc,b x hx]; exact e x hx)

variable {g : X → C} {M : code.Rep X}

theorem Repeats.extremeShift (rep : Repeats g) (tr : TranslationInvariant M)
    (F E : Finset X) {b : ℕ} (blue : b = 3 ∨ b = 4) :
    ∃ t, (∀ x ∈ F, g (x+t) = g x) ∧ ∀ x ∈ F, Extreme M E b (x+t) := by
  classical
  obtain ⟨D,h⟩ := rep F
  obtain ⟨s,_,hi⟩ := extreme M (.inl rfl) blue 0
    (D.biUnion fun d ↦ F.biUnion fun z ↦ E.image fun x ↦ x-(z+d))
  obtain ⟨d,hd,e⟩ := h s
  refine ⟨d+s,e,fun z fz x ex ↦ ?_⟩
  have a := hi (x-(z+d)) (Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_biUnion.mpr
    ⟨z,fz,Finset.mem_image_of_mem _ ex⟩⟩)
  rwa [← add_assoc z d s,add_comm (z+d) s,← sub_add_cancel x (z+d),tr]

private theorem copyBlock {f : X → C} (cp : Copies g f) (tr : TranslationInvariant M)
    {c : C} (a : Block M (fun x ↦ f x = c)) : Block M (fun x ↦ g x = c) := by
  classical
  intro x hx
  by_contra! no
  obtain ⟨y,hy,xy⟩ := no 1 (.inl rfl)
  obtain ⟨z,hz,xz⟩ := no 2 (.inr rfl)
  obtain ⟨t,h⟩ := cp {x,y,z}
  obtain ⟨b,rb,miss⟩ := a (x+t) ((h x (by simp)).trans hx)
  rcases rb with rfl | rfl
  · exact miss _ ((h y (by simp)).trans hy) ((tr x y t).trans xy)
  · exact miss _ ((h z (by simp)).trans hz) ((tr x z t).trans xz)

/-- A three-class separator with a uniformly recurrent colouring. -/
structure Recurrent (M : code.Rep X) extends Partition M where
  colour : X → Fin 3
  repeats : Repeats colour
  lowEq : ∀ x, L x ↔ colour x = 0
  highEq : ∀ x, H x ↔ colour x = 1
  wallEq : ∀ x, W x ↔ colour x = 2

theorem recurrentPartition (tr : TranslationInvariant M) : Nonempty (Recurrent M) := by
  classical
  choose l h w ret _ using returns M 0 (.inl rfl) (.inl rfl)
  obtain ⟨Q,_⟩ := frameOfReturns M l h w ret
  let P := Q.forward
  let f (x) : Fin 3 := if P.L x then 0 else if P.H x then 1 else 2
  have lo (x) (e : f x = 0) : P.L x := by
    unfold f at e; split_ifs at e <;> first | assumption | contradiction
  have hi (x) (e : f x = 1) : P.H x := by
    unfold f at e; split_ifs at e <;> first | assumption | contradiction
  have wa (x) (e : f x = 2) : P.W x := by
    unfold f at e
    split_ifs at e with a b
    · contradiction
    · contradiction
    · exact ((P.cover x).resolve_left a).resolve_left b
  obtain ⟨g,cp,r⟩ := recurrentCopy f
  have small {A B : X → Prop} (blk : Block M A) (sub : ∀ x, B x → A x) : Block M B := by
    intro x hx
    obtain ⟨d,rd,n⟩ := blk _ (sub x hx)
    exact ⟨d,rd,fun y hy ↦ n _ (sub y hy)⟩
  refine ⟨⟨⟨fun x ↦ g x = 0,fun x ↦ g x = 1,fun x ↦ g x = 2,
    fun x ↦ by omega,?_,copyBlock cp tr (small P.low lo),copyBlock cp tr (small P.high hi),
    copyBlock cp tr (small P.wall wa)⟩,g,r,fun _ ↦ Iff.rfl,fun _ ↦ Iff.rfl,fun _ ↦ Iff.rfl⟩⟩
  intro x y hx hy xy
  obtain ⟨t,e⟩ := cp {x,y}
  exact P.cut _ _ (hi _ ((e x (by simp)).trans hx)) (lo _ ((e y (by simp)).trans hy))
    ((tr x y t).trans xy)

namespace Recurrent

variable (P : Recurrent M) (tr : TranslationInvariant M)

include tr in
theorem oneIndependent : Independent M P.H ∨ Independent M P.L := by
  classical
  by_cases h : Independent M P.H
  · exact .inl h
  unfold Independent at h
  push Not at h
  obtain ⟨x,y,hx,hy,r⟩ := h
  have pair : ∃ a b, P.H a ∧ P.H b ∧ M.L a b = 1 := by
    rcases r with e | e
    · exact ⟨x,y,hx,hy,e⟩
    · exact ⟨y,x,hy,hx,by rw [M.L_conv sound.lawful x y,e]; rfl⟩
  obtain ⟨a,b,ha,hb,ab⟩ := pair
  right
  intro z w lz lw zw
  obtain ⟨t,e,hi⟩ := P.repeats.extremeShift tr {z,w} {a,b} (.inl rfl)
  have lift (u) (m : u ∈ ({z,w} : Finset X)) (p : P.L u) :=
    (P.lowEq _).mpr ((e u m).trans ((P.lowEq u).mp p))
  apply P.highChain ha hb ab (z+t) (w+t)
    ⟨lift z (by simp) lz,hi z (by simp)⟩ ⟨lift w (by simp) lw,hi w (by simp)⟩
  rwa [tr]

theorem negLabel (x y : X) (tr : TranslationInvariant M) :
    M.L (-x) (-y) = M.L y x := by
  rw [← tr (-x) (-y) (x+y),neg_add_cancel_left,add_comm x y,neg_add_cancel_left]

theorem negBlock {A : X → Prop} (tr : TranslationInvariant M) (b : Block M A) :
    Block M (fun x ↦ A (-x)) := by
  intro x ax
  obtain ⟨d,rd,n⟩ := b _ ax
  refine ⟨3-d,by unfold Red at *; omega,fun y ay e ↦ n _ ay ?_⟩
  rw [negLabel x y tr,M.L_conv sound.lawful x y,e]
  rcases rd with rfl | rfl <;> rfl

/-- Inversion reverses both colours and exchanges the blue sides. -/
def mirror (tr : TranslationInvariant M) : Recurrent M where
  L x := P.H (-x)
  H x := P.L (-x)
  W x := P.W (-x)
  cover x := by have := P.cover (-x); tauto
  cut x y hx hy e := P.cut _ _ hy hx ((negLabel y x tr).trans e)
  low := negBlock tr P.high
  high := negBlock tr P.low
  wall := negBlock tr P.wall
  colour x := 1 - P.colour (-x)
  lowEq x := by rw [P.highEq]; exact (by decide : ∀ a : Fin 3, a = 1 ↔ 1-a = 0) _
  highEq x := by rw [P.lowEq]; exact (by decide : ∀ a : Fin 3, a = 0 ↔ 1-a = 1) _
  wallEq x := by rw [P.wallEq]; exact (by decide : ∀ a : Fin 3, a = 2 ↔ 1-a = 2) _
  repeats := by
    classical
    intro F
    obtain ⟨D,h⟩ := P.repeats (F.image Neg.neg)
    refine ⟨D.image Neg.neg,fun t ↦ ?_⟩
    obtain ⟨d,hd,e⟩ := h (-t)
    refine ⟨-d,Finset.mem_image_of_mem _ hd,fun x hx ↦ ?_⟩
    dsimp only
    rw [show -(x+(-d+t)) = -x+(d + -t) by abel,e _ (Finset.mem_image_of_mem _ hx)]

end Recurrent

theorem recurrentUpper (tr : TranslationInvariant M) :
    ∃ P : Recurrent M, Independent M P.H := by
  obtain ⟨P⟩ := recurrentPartition tr
  rcases P.oneIndependent tr with h | h
  · exact ⟨P,h⟩
  refine ⟨P.mirror tr,fun x y hx hy r ↦ h _ _ hy hx ?_⟩
  rwa [Recurrent.negLabel y x tr]

end RACatalog.S0N2.RA79
