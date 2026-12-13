/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutExclusive
public import Solution.Theory.RA79.Chromatic

/-!
# A cut forces a five-colouring

Each side is a block together with an independent set. The two sides
can use the same three colours. In a fixed six-chromatic representation
the directed diameter after deleting any block is uniformly bounded.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion Filter

variable {X : Type*} {M : code.Rep X} {b : ℕ} {S : Split M b}

namespace Deletion.Split

theorem belowIndependent {h} (u : S.A h) :
    Independent M (fun x ↦ S.D x ∧ M.L x h = b) := by
  obtain ⟨d,r,m⟩ := S.block h u
  have p : S.Role h d := ⟨u,r,m⟩
  intro x y a c e
  by_cases l : M.L x y = d
  · exact S.notOnly d x (rigidOnly a.1 c.1 p a.2 c.2 l)
  have f : M.L y x = d := (rev e rfl).trans (by unfold Red at *; omega)
  exact S.notOnly d y (rigidOnly c.1 a.1 p c.2 a.2 f)

/-- One block meets every red edge in the upper piece. -/
theorem side (S : Split M b) :
    ∃ B : X → Prop, Block M B ∧ Independent M (fun x ↦ S.D x ∧ ¬ B x) := by
  classical
  choose h u _ m using S.highRole (.inl rfl)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let B (x) := ∀ᶠ F in f, Red (M.L x (h F))
  have blue (x) (n : ¬ B x) : ∀ᶠ F in f, M.L x (h F) = b := by
    have t : ∀ᶠ F in f, ¬ Red (M.L x (h F)) :=
      Ultrafilter.frequently_iff_eventually.mp (by
        change ¬ ∀ᶠ F in f, ¬ ¬ Red (M.L x (h F))
        simpa [B] using n)
    have v : ∀ᶠ F in f, {x} ⊆ F :=
      (eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _)
    exact (t.and v).mono fun F e ↦ (m F x (e.2 (Finset.mem_singleton_self _))).resolve_left e.1
  refine ⟨B,limitBlock M (f := f) h (fun _ p ↦ p),fun x y a c ↦ ?_⟩
  obtain ⟨F,r,s⟩ := ((blue x a.2).and (blue y c.2)).exists
  exact belowIndependent (S := S) (u F).1 _ _ ⟨a.1,r⟩ ⟨c.1,s⟩

theorem complement (S : Split M b) :
    ∃ B : X → Prop, Block M B ∧ Independent M (fun x ↦ ¬ S.A x ∧ ¬ B x) := by
  obtain ⟨P,p,i⟩ := S.side
  obtain ⟨Q,q,j⟩ := S.swap.side
  let B (x) := (S.D x ∧ P x) ∨ (S.C x ∧ Q x)
  have n {x y} (a : S.C x) (c : S.D y) (r : Red (M.L x y)) := rb r S.k (S.cross a c)
  refine ⟨B,?_,?_⟩
  · intro x a
    rcases a with ⟨u,v⟩|⟨u,v⟩
    · obtain ⟨d,r,m⟩ := p x v
      refine ⟨d,r,fun y c e ↦ ?_⟩
      rcases c with l|l
      · exact m y l.2 e
      exact n l.1 u (reverseRed M (show Red (M.L x y) from e.symm ▸ r))
    obtain ⟨d,r,m⟩ := q x v
    refine ⟨d,r,fun y c e ↦ ?_⟩
    rcases c with l|l
    · exact n u l.1 (e.symm ▸ r)
    exact m y l.2 e
  intro x y a c r
  rcases (S.cover x).resolve_left a.1 with u|u <;>
    rcases (S.cover y).resolve_left c.1 with v|v
  · exact j _ _ ⟨u,fun g ↦ a.2 (.inr ⟨u,g⟩)⟩ ⟨v,fun g ↦ c.2 (.inr ⟨v,g⟩)⟩ r
  · exact n u v r
  · exact n v u (reverseRed M r)
  exact i _ _ ⟨u,fun g ↦ a.2 (.inl ⟨u,g⟩)⟩ ⟨v,fun g ↦ c.2 (.inl ⟨v,g⟩)⟩ r

theorem five (S : Split M b) : Colourable M 5 := by
  obtain ⟨B,a,i⟩ := S.complement
  obtain ⟨k,m⟩ := palette M S.block a (fun _ ↦ (0 : Fin 1))
  refine ⟨k,fun x y r e ↦ ?_⟩
  obtain ⟨u,v,w,g,_⟩ := m _ _ r e
  exact i x y ⟨u,v⟩ ⟨w,g⟩ r

end Deletion.Split

theorem sixConnected (n : ¬ Colourable M 5) {A : X → Prop} (a : Block M A)
    {x y} (u : ¬ A x) (v : ¬ A y) : OutsidePath M A 3 x y := by
  by_contra f
  obtain ⟨T,_⟩ := splitOfFailure a u v f
  exact n T.five

/-- The bound may depend on M, but works for every block and pair of points. -/
theorem sixDiameter (n : ¬ Colourable M 5) :
    ∃ N : ℕ, ∀ A : X → Prop, Block M A → ∀ x y, ¬ A x → ¬ A y →
      ∃ l ≤ N, OutsideWalk M A 3 x l y := by
  classical
  open Deletion.Product in
    by_contra! fail
    choose A a x y u v bad using fail
    let R : ℕ → code.Rep X := fun _ ↦ M
    have large : ¬ Colourable (network R) 5 := by
      rintro ⟨k,p⟩
      refine n ⟨fun z ↦ k (put (fun _ ↦ z)),fun s t r ↦ p _ _ ?_⟩
      obtain ⟨_,i,j,e⟩ := ((out (fun _ : ℕ ↦ s)).and ((out (fun _ : ℕ ↦ t)).and
        (hit R (put (fun _ ↦ s)) (put (fun _ ↦ t))))).exists
      rw [i,j] at e
      change Red (label R (put (fun _ ↦ s)) (put (fun _ ↦ t)))
      rw [← e]
      exact r
    have avoid (z : ℕ → X) (w : ∀ i, ¬ A i (z i)) : ¬ part A (put z) := by
      intro h
      obtain ⟨i,g,t⟩ := ((out z).and h).exists
      exact w i (g ▸ t)
    obtain ⟨l,m⟩ := transfer R A (sixConnected large (block R A a) (avoid x u) (avoid y v))
    have big : ∀ᶠ i in F, l ≤ i := (eventually_ge_atTop l).filter_mono (Ultrafilter.of_le _)
    obtain ⟨i,e,f,w,g⟩ := ((out x).and ((out y).and (big.and m))).exists
    exact bad i l w (by rwa [e,f] at g)

end RACatalog.S0N2.RA79
