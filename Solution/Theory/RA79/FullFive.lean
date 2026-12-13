/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullSmall

/-! # A single full complement gives five colours -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

/-- Every active upper complement misses a returning sign. -/
def AllSmall (M : code.Rep X) (L H W : X → Prop) (b : ℕ) :=
  ∀ A, Active M L H W b A → ∀ i, H i → ¬ A i → ¬ Both M H W (7 - b) i

include k cov cut ind apart disj wy hz lx

/-- If five colours are impossible, forcing the full complement
into an opposite block gives another full complement. -/
theorem Mixed.next (g : Mixed M L H W b A) (no : ¬ Colourable M 5) :
    ∃ B, Mixed M H L W (7 - b) B ∧ ∀ i, H i → ¬ A i → B i := by
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (a : H v) (e : M.L s v = 7 - b) :=
    cut v s a l ((flip M (br k) e).trans (bd k))
  obtain ⟨B,c,put⟩ := activeCover (br k) swap rc ind disj apart wy lx hz g.a.free
    (fun i m ↦ g.full i m.1 m.2)
  have small := mt (fiveOfFull (br k) swap rc ind disj apart wy lx hz) no
  refine ⟨B,mixedOfNotAll small c ?_,fun i h n ↦ put i ⟨h,n⟩⟩
  intro u l n
  by_contra bad
  have p : FullSmall M L H W b A B := by
    refine ⟨g,c,fun i h m ↦ put i ⟨h,m⟩,fun v lv nv ↦ ?_⟩
    simpa only [bd k] using c.withoutBoth l n bad lv nv
  exact no (p.five k cov cut ind apart disj wy hz lx)

/-- Two consecutive forced inclusions are enough. An uncovered
upper point would give precisely the edge forbidden by noEdgeOfThree. -/
theorem fiveOfOneFull (a : Active M L H W b A) (h : H i) (n : ¬ A i)
    (t : Both M H W (7 - b) i) : Colourable M 5 := by
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  by_contra no
  have g := mixedOfNotAll (mt (fiveOfFull k cov cut ind apart disj wy hz lx) no) a
    (fun j m o ↦ by_contra fun bad ↦ a.withoutBoth m o bad h n t)
  obtain ⟨B,f,put⟩ := g.next k cov cut ind apart disj wy hz lx no
  obtain ⟨C,e,inc⟩ := f.next (br k) swap rc ind disj apart wy lx hz no
  rw [bd k] at e
  have rest (v) (nv : ¬ B v) (mv : ¬ C v) : W v := by
    rcases cov v with l|u|w
    · exact (mv (inc v l nv)).elim
    · exfalso
      obtain ⟨w,ww,vw⟩ := f.a.exit v nv
      have av : A v := by_contra fun o ↦ nv (put v u o)
      obtain ⟨d,r,miss⟩ := g.a.block v av
      obtain ⟨j,hj,vj⟩ := bothAtExit M (br k) swap rc ind u ww vw r
      have nj : ¬ A j := fun m ↦ miss j m vj
      exact g.noEdgeOfThree k cov cut ind apart disj wy hz lx f.a
        (fun p l m ↦ by simpa only [bd k] using f.full p l m) e.a e.full inc
        hj nj (put j hj nj) (e.full v u mv) (reverseRed M (vj.symm ▸ r))
    exact w
  obtain ⟨z,diff⟩ := palette M f.a.block e.a.block (fun _ ↦ (0 : Fin 1))
  refine no ⟨z,fun v w r m ↦ ?_⟩
  obtain ⟨p,q,s,t,_⟩ := diff v w r m
  exact ind v w (rest v p q) (rest w s t) r

theorem sixSmall (six : ExactPalette M 6) : AllSmall M L H W b := by
  intro A a i h n t
  obtain ⟨f,diff⟩ := fiveOfOneFull k cov cut ind apart disj wy hz lx a h n t
  obtain ⟨_,test⟩ := six.2
  obtain ⟨u,_,v,_,r,e⟩ := test f
  exact diff u v r e

/-- All covers are small on both sides. On the side without
blank recurrent vertices they all have a singleton type. -/
def SmallSides (M : code.Rep X) (L H W : X → Prop) (b : ℕ) :=
  AllSmall M L H W b ∧ AllSmall M H L W (7 - b) ∧
    (SingletonSide M L H W b ∨ SingletonSide M H L W (7 - b))

theorem smallSides (six : ExactPalette M 6) : SmallSides M L H W b := by
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  exact ⟨sixSmall k cov cut ind apart disj wy hz lx six,
    sixSmall (br k) swap rc ind disj apart wy lx hz six,
    sixSingle k cov cut ind apart disj wy hz lx six⟩

end RACatalog.S0N2.RA79.IndependentCut
