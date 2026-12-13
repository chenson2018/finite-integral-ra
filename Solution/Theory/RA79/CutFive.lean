/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleFree
public import Solution.Theory.RA79.SingleMove
public import Solution.Theory.RA79.SingleShift
public import Solution.Theory.RA79.SingleRegular

/-! # Five colours from an independent separator -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

include k cov cut ind apart disj wy hz lx

/-- Put all singletons of the lower sign together, sharing their
colour with the remaining upper points that avoid them. -/
theorem fiveOfRegular (six : ExactPalette M 6) (r : Red d)
    (a : SignedCover M L H W b (3 - d) A) (c : SignedCover M H L W (7 - b) d B)
    (reg : RegularSide M L W (7 - b) B) : Colourable M 5 := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  have free := regularFree (br k) swap rc ind disj apart wy lx hz six r c reg
  have shared : Independent M (fun v ↦ Single M L W (7 - b) d v ∨
      (H v ∧ A v ∧ ¬ HasNext M H A d v ∧ ¬ MeetsSingle M L W b d v)) := by
    intro u v m n e
    rcases m with l|l <;> rcases n with g|g
    · exact free _ _ l g e
    · exact g.2.2.2 ⟨u,l,reverseRed M e⟩
    · exact l.2.2.2 ⟨v,g,e⟩
    by_cases h : M.L u v = d
    · exact l.2.2.1 ⟨v,g.1,g.2.1,h⟩
    exact g.2.2.1 ⟨u,l.1,l.2.1,by have := rev e rfl; unfold Red at e r; omega⟩
  apply fiveClasses ind (moveFree k cov cut ind apart disj wy hz lx six r a)
    shared (stayFree r a) (shiftFree k cov cut ind apart disj wy hz lx six r a c reg)
  intro u
  rcases cov u with l|h|w
  · by_cases s : Single M L W (7 - b) d u
    · exact .inr (.inr (.inl (.inl s)))
    have rest : Rest M L W (7 - b) d u := ⟨l,s⟩
    by_cases f : MeetsClass M H A u
    · by_cases g : Both M L W b u
      · exact .inr (.inr (.inr (.inr (.inr ⟨rest,.inr ⟨f,g⟩⟩))))
      exact .inr (.inl (.inr ⟨rest,f,g⟩))
    by_cases g : HasPrev M L W b d u
    · exact .inr (.inr (.inr (.inr (.inr ⟨rest,.inl ⟨g,f⟩⟩))))
    exact .inr (.inr (.inr (.inl (.inr ⟨rest,g,f⟩))))
  · by_cases m : A u
    · by_cases n : HasNext M H A d u
      · exact .inr (.inl (.inl ⟨h,m,n⟩))
      by_cases f : MeetsSingle M L W b d u
      · exact .inr (.inr (.inr (.inr (.inl ⟨h,m,n,f⟩))))
      exact .inr (.inr (.inl (.inr ⟨h,m,n,f⟩)))
    exact .inr (.inr (.inr (.inl (.inl ⟨h,m⟩))))
  exact .inl w

theorem noSix (six : ExactPalette M 6) : False := by
  obtain ⟨_,A,B,d,r,a,c,_⟩ := sixLinked k cov cut ind apart disj wy hz lx six
  have five : Colourable M 5 := by
    rcases oneRegular k cov cut ind apart disj wy hz lx six (rr r) (by rwa [rd r]) c
      (A := A) with reg|reg
    · exact fiveOfRegular k cov cut ind apart disj wy hz lx six (rr r) (by rwa [rd r]) c reg
        (A := A)
    have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
    have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
      cut v u g m ((flip M (br k) e).trans (bd k))
    exact fiveOfRegular (br k) swap rc ind disj apart wy lx hz six r c
      (by rwa [bd k]) (by rwa [bd k]) (B := A)
  obtain ⟨f,diff⟩ := five
  obtain ⟨_,test⟩ := six.2
  obtain ⟨u,_,v,_,e,g⟩ := test f
  exact diff u v e g

/-- Any nonempty independent separator with nonempty sides gives
a proper five-colouring of the whole red graph. -/
theorem fiveOfSeparator : Colourable M 5 := by
  let : Nonempty X := ⟨x⟩
  by_contra n
  exact noSix k cov cut ind apart disj wy hz lx
    ⟨six M,finitePalette M _ fun f h ↦ n ⟨f,h⟩⟩

end RACatalog.S0N2.RA79.IndependentCut
