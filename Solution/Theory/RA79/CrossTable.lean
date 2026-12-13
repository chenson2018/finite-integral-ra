/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BlueMatching
public import Solution.Theory.RA79.CommonMiddles
public import Solution.Theory.RA79.RectangleCover

/-!
# A finite table for the red edges between opposite ends

If every jointly red pair of end probes is separated, finitely many
rectangles suffice to cover all red edges between two ordinary regions.
The outer sets and bounded middle chains retain the properties of
`MiddleSets`.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

def JointSeparation (M : code.Rep X) (b : ℕ) :=
  ∀ H L, AtEnd M b H → AtEnd M (7 - b) L → JointRed M H L →
    ∃ W, Escapes W ∧ first M H W = b ∧ first M L W = 7 - b

theorem crossTable [Nonempty X] (k : Blue b) (sep : JointSeparation M b) :
    ∃ (F : Finset X) (U : Finset (SeparatedPair M b)) (A B C : ↥U → Set X),
      (∀ i, A i ∈ i.val.H ∧ B i ∈ i.val.L ∧ C i ∈ i.val.W ∧ MiddleSets M b (A i) (B i) (C i)) ∧
      ∀ x y, Extreme M F b x → Extreme M F (7 - b) y →
        (Red (M.L x y) ↔ ∃ i, x ∈ A i ∧ y ∈ B i) := by
  classical
  choose A B C good using fun P : SeparatedPair M b ↦
    commonMiddles k P.hi P.lo P.left P.right P.mid
  suffices cover : ∃ (F : Finset X) (S : Finset (SeparatedPair M b)),
      ∀ x y, Extreme M F b x → Extreme M F (7 - b) y → Red (M.L x y) →
        ∃ p ∈ S, x ∈ A p ∧ y ∈ B p by
    obtain ⟨F,U,c⟩ := cover
    refine ⟨F,U,fun i ↦ A i.val,fun i ↦ B i.val,fun i ↦ C i.val,
      fun i ↦ good i.val,fun x y h l ↦ ⟨fun r ↦ ?_,?_⟩⟩
    · obtain ⟨p,m,t⟩ := c x y h l r
      exact ⟨⟨p,m⟩,t⟩
    rintro ⟨i,u,v⟩
    exact (good i.val).2.2.2.cross _ u _ v
  by_contra! bad
  let J := Finset X × Finset (SeparatedPair M b)
  choose x y hi lo red miss using fun j : J ↦ bad j.1 j.2
  let V := Ultrafilter.of (atTop : Filter J)
  have big (j : J) : ∀ᶠ l in V, j ≤ l :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  have h : AtEnd M b (V.map x) :=
    fun F ↦ (big (F,∅)).mono fun j m p a ↦ hi j p (m.1 a)
  have l : AtEnd M (7 - b) (V.map y) :=
    fun F ↦ (big (F,∅)).mono fun j m p a ↦ lo j p (m.1 a)
  have signs : ∀ᶠ j in V, ∃ d : Fin 5, Red d.val ∧ M.L (x j) (y j) = d.val :=
    Eventually.of_forall fun j ↦ ⟨⟨_,M.lt _ _⟩,red j,rfl⟩
  obtain ⟨d,f⟩ := Ultrafilter.eventually_exists_iff.mp signs
  obtain ⟨_,r,_⟩ := f.exists
  obtain ⟨W,w,u,v⟩ := sep _ _ h l ⟨_,r,ofMaps V x y (f.mono fun _ t ↦ t.2)⟩
  let p : SeparatedPair M b := ⟨_,_,W,h,l,w,u,v⟩
  have s : ∀ᶠ j in V, x j ∈ A p := (good p).1
  have t : ∀ᶠ j in V, y j ∈ B p := (good p).2.1
  obtain ⟨j,m,a,c⟩ := ((big (∅,{p})).and (s.and t)).exists
  exact miss j p (m.2 (by simp)) a c

end RACatalog.S0N2.RA79.PairSamples
