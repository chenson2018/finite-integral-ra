/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointRole

/-! # Five colours from one empty recurrent type at each end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

theorem fiveClasses {A B C D E : X → Prop}
    (a : Independent M A) (c : Independent M B) (f : Independent M C)
    (g : Independent M D) (h : Independent M E)
    (cover : ∀ i, A i ∨ B i ∨ C i ∨ D i ∨ E i) : Colourable M 5 := by
  let P (d : Fin 5) := if d = 0 then A else if d = 1 then B else if d = 2 then C else
    if d = 3 then D else E
  have pick (i) : ∃ d, P d i := by
    rcases cover i with m|m|m|m|m
    · exact ⟨0,m⟩
    · exact ⟨1,m⟩
    · exact ⟨2,m⟩
    · exact ⟨3,m⟩
    exact ⟨4,m⟩
  have free (d) : Independent M (P d) := by
    unfold P
    split_ifs
    · exact a
    · exact c
    · exact f
    · exact g
    exact h
  choose l m using pick
  exact ⟨l,fun i j r e ↦ free _ i j (m i) (e.symm ▸ m j) r⟩

include k cov cut ind apart disj wy hz lx

theorem fiveOfBlank (h : Blank M H W b i) (l : Blank M L W (7 - b) p) :
    Colourable M 5 := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have a := division k cov cut ind apart disj wy hz lx h l
  have c := division (br k) swap rc ind disj apart wy lx hz l (by rw [bd k]; exact h)
  have none : Independent M (fun u ↦ Blank M H W b u ∨ Blank M L W (7 - b) u) := by
    intro u v s t r
    rcases s with s|s <;> rcases t with t|t
    · exact a.free _ _ s t r
    · exact blankCross k cov cut ind apart disj wy lx s t.1 (reverseRed M r)
    · exact blankCross k cov cut ind apart disj wy lx t s.1 r
    exact c.free _ _ s t r
  have two : Independent M (fun u ↦ Isolated M H W b u ∨ Isolated M L W (7 - b) u) := by
    have miss (u v) (s : Isolated M H W b u) (t : Isolated M L W (7 - b) v)
        (r : Red (M.L u v)) := t.1.2 ((upperIff (br k) swap rc ind disj apart wy lx
          s.1.1 t.1.1 r).mpr (s.2.1 _ r))
    intro u v s t r
    rcases s with s|s <;> rcases t with t|t
    · exact s.2.2 v t.1 r
    · exact miss u v s t r
    · exact miss v u t s (reverseRed M r)
    exact s.2.2 v t.1 r
  apply fiveClasses ind none two (sharedRole k cov cut ind apart disj wy hz lx a c (.inl rfl))
    (sharedRole k cov cut ind apart disj wy hz lx a c (.inr rfl))
  intro u
  rcases cov u with m|m|m
  · have := c.first m
    tauto
  · have := a.first m
    tauto
  exact .inl m

theorem fiveOfNoCross
    (cross : ∀ i p, Core M H W b i → Core M L W (7 - b) p → ¬ Red (M.L p i)) :
    Colourable M 5 := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨i,h⟩ := blankOfNoCross k cov cut ind apart disj wy hz lx cross
  obtain ⟨p,l⟩ := blankOfNoCross (br k) swap rc ind disj apart wy lx hz
    (by rw [bd k]; exact fun u v m n r ↦ cross v u n m (reverseRed M r))
  exact fiveOfBlank k cov cut ind apart disj wy hz lx h l

end RACatalog.S0N2.RA79.IndependentCut
