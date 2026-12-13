/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CommonMiddles
public import Solution.Theory.RA79.RefineProbes

/-!
# Retaining common middles while making the cross sign constant

Use the separated probes with opposite ordered signs supplied by
the external argument in `high_triangles/rectangle/opposite.md`.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L W : Ultrafilter X}

theorem MiddleSets.shrink {A B C D E : Set X} (m : MiddleSets M b A B C)
    (u : D ⊆ A) (v : E ⊆ B) : MiddleSets M b D E C := by
  refine ⟨fun x y p q ↦ m.left x y (u p) (u q),fun x y p q ↦ m.right x y (v p) (v q),
    m.centre,fun x p y q ↦ m.cross x (u p) y (v q),
    fun z p ↦ ⟨fun a ↦ (m.apart z p).1 (u a),fun a ↦ (m.apart z p).2 (v a)⟩,
    m.bounded,fun F G J ↦ ?_⟩
  obtain ⟨z,p,q,s,t⟩ := m.common F G J
  exact ⟨z,p,q,fun x a c ↦ s x a (u c),fun y a c ↦ t y a (v c)⟩

theorem constantMiddles [Nonempty X] [Countable X] (k : Blue b)
    (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    (u : first M H W = b) (v : first M L W = 7 - b)
    (esc : Escapes W) (s : first M L H = 3 - first M H L) :
    ∃ A B C : Set X, MiddleSets M b A B C ∧ C ∈ W ∧
      (∀ F : Finset X, ∃ x ∈ A, Extreme M F b x) ∧
      (∀ F : Finset X, ∃ y ∈ B, Extreme M F (7 - b) y) ∧
      ∀ x ∈ A, ∀ y ∈ B, M.L x y = first M H L := by
  classical
  obtain ⟨A,B,C,a,c,w,m⟩ := commonMiddles k hi lo u v esc
  obtain ⟨F,onto⟩ := exists_surjective_nat (Finset X)
  let P (i : ℕ) := if i = 0 then H else L
  let R (i n : ℕ) (x : X) := if i = 0 then x ∈ A ∧ Extreme M (F n) b x
    else x ∈ B ∧ Extreme M (F n) (7 - b) x
  have tests (i n) : ∀ᶠ x in P i, R i n x := by
    by_cases h : i = 0
    · simpa [P,R,h] using ((show ∀ᶠ x in H, x ∈ A from a).and (hi (F n)))
    simpa [P,R,h] using ((show ∀ᶠ x in L, x ∈ B from c).and (lo (F n)))
  obtain ⟨Q,g,_,_,rect⟩ := refineProbes M P R tests
  have conv : code.conv (first M L H) = first M H L := by
    rw [s]
    rcases (betweenHits k hi lo u v).1 with p|p <;> rw [p] <;> rfl
  obtain ⟨D,f,E,h,t⟩ := eventually_prod_iff.mp (rect 0 1 (by decide))
  refine ⟨{x | x ∈ A ∧ D x},{y | y ∈ B ∧ E y},C,m.shrink
    (fun _ p ↦ p.1) (fun _ p ↦ p.1),w,?_,?_,?_⟩
  · intro G
    obtain ⟨n,rfl⟩ := onto G
    obtain ⟨x,p,q⟩ := ((g 0 n).and f).exists
    change x ∈ A ∧ Extreme M (F n) b x at p
    exact ⟨x,⟨p.1,q⟩,p.2⟩
  · intro G
    obtain ⟨n,rfl⟩ := onto G
    obtain ⟨y,p,q⟩ := ((g 1 n).and h).exists
    change y ∈ B ∧ Extreme M (F n) (7 - b) y at p
    exact ⟨y,⟨p.1,q⟩,p.2⟩
  intro x p y q
  rcases t p.2 q.2 with e|e
  · exact e
  exact e.trans conv

/-- This version works on arbitrary bases, starting from the stronger
hypothesis supplied by the constant rectangle and companion arguments. -/
theorem constantMiddlesOfRectangle [Nonempty X] (k : Blue b)
    (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    (u : first M H W = b) (v : first M L W = 7 - b)
    (esc : Escapes W) {d : ℕ}
    (uniform : ∀ᶠ p in (H : Filter X) ×ˢ (L : Filter X), M.L p.1 p.2 = d) :
    ∃ A B C : Set X, MiddleSets M b A B C ∧ A ∈ H ∧ B ∈ L ∧ C ∈ W ∧
      ∀ x ∈ A, ∀ y ∈ B, M.L x y = d := by
  obtain ⟨A,B,C,a,c,w,m⟩ := commonMiddles k hi lo u v esc
  obtain ⟨D,f,E,h,t⟩ := eventually_prod_iff.mp uniform
  refine ⟨{x | x ∈ A ∧ D x},{y | y ∈ B ∧ E y},C,m.shrink
    (fun _ p ↦ p.1) (fun _ p ↦ p.1),?_,?_,w,fun _ p _ q ↦ t p.2 q.2⟩
  · exact (show ∀ᶠ x in H, x ∈ A from a).and f
  · exact (show ∀ᶠ y in L, y ∈ B from c).and h

end RACatalog.S0N2.RA79.PairSamples
