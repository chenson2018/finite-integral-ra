/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndCard
public import Solution.Theory.RA79.Extremes

/-! # Common red neighbours for prefixes of an alternating chain

A collision of two distinct columns at any single later probe
suffices. The two alternating labels can be opposite red signs.
The common neighbour may depend on the prefix.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {b a : ℕ}

/-- One infinite chain for each test. Every finite initial segment
has a common red neighbour, always with the specified sign. -/
def AnchoredAlternation (M : code.Rep X) (b : ℕ) :=
  ∃ (z : X) (c d a : ℕ), c ≠ d ∧ Red a ∧ ∀ F : Finset X, ∃ x y : ℕ → X,
    (∀ i, Extreme M F b (x i) ∧ Extreme M F b (y i)) ∧
    (∀ i, M.L z (x i) = c ∧ M.L z (y i) = d ∧ M.L (x i) (y i) = b) ∧
    (∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (x i) (y j) = b ∧
      M.L (y i) (x j) = b ∧ M.L (y i) (y j) = b) ∧
    ∀ n : ℕ, ∃ p, ∀ i < n, M.L (x i) p = a ∧ M.L (y i) p = a

namespace EndColumn
noncomputable section
variable {s t : Probe M}

theorem anchored (k : Blue b) (f : Far s b) (g : Far t b)
    (ne : col s ≠ col t) (w : Probe M) (r : Red a) (u : s.L w = a) (v : t.L w = a) :
    AnchoredAlternation M b := by
  have diff : ∃ z, col s z ≠ col t z := Function.ne_iff.mp ne
  obtain ⟨z,d⟩ := diff
  refine ⟨z,_,_,_,d,r,fun F ↦ ?_⟩
  let D (x : X) := Extreme M F b x ∧ ∀ᶠ j in U X, M.L x (w.val j) = a
  have many (p : Probe M) (h : Far p b) (e : p.L w = a) :
      ∀ᶠ i in U X, D (p.val i) :=
    (h F).and ((labels p w).mono fun _ y ↦ y.mono fun _ l ↦ l.trans e)
  have blue {p q : Probe M} (e : p.L w = a) (l : q.L w = a) : ¬ Red (p.L q) := by
    intro h
    have j := cycle h (e.symm ▸ r) (l.symm ▸ r)
    unfold Red at h
    omega
  obtain ⟨x,y,h,sep,ord⟩ := interleaveOn k f g (blue u v) (blue v u) z D
    (many _ f u) (many _ g v)
  refine ⟨x,y,fun i ↦ ⟨(h i).1.1,(h i).2.1⟩,sep,ord,fun n ↦ ?_⟩
  have all : ∀ᶠ j in U X, ∀ i ∈ Finset.range n,
      M.L (x i) (w.val j) = a ∧ M.L (y i) (w.val j) = a :=
    (eventually_all_finset _).mpr fun i _ ↦ (h i).1.2.and (h i).2.2
  obtain ⟨j,q⟩ := all.exists
  exact ⟨_,fun i l ↦ q i (Finset.mem_range.mpr l)⟩

/-- With no anchored alternation, a fixed later probe can receive
at most one representative of each red sign. -/
theorem uniqueEarlier (k : Blue b) (no : ¬ AnchoredAlternation M b)
    (i j : Index M b) (w : Probe M) (r : Red a) (u : (pick i).L w = a)
    (v : (pick j).L w = a) : i = j :=
  ext (by_contra fun ne ↦ no (anchored k (far i) (far j) ne w r u v))


private theorem coveringTriple [Nonempty X] (M : code.Rep X) :
    ∃ w : Fin 3 → Probe M, ∀ s : Probe M, ∃ i, Red (s.L (w i)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  choose l h m ret _ using returns M x (.inl rfl) (.inl rfl)
  let p : Probe M := ⟨l⟩
  let q : Probe M := ⟨h⟩
  let w : Probe M := ⟨m⟩
  have t : Reciprocal.Return p q w 3 :=
    ⟨.inl rfl,fun F ↦ (large F).mono fun i le y r ↦ (ret i).low y (le r),
      fun F ↦ (large F).mono fun i le y r ↦ (ret i).high y (le r),
      Eventually.of_forall fun i ↦ (ret i).edge,Eventually.of_forall fun i ↦ (ret i).up,
      Eventually.of_forall fun i ↦ (ret i).down⟩
  refine ⟨fun i ↦ if i = 0 then p else if i = 1 then q else w,fun s ↦ ?_⟩
  rcases t.cover s with a|a|a
  · exact ⟨0,a⟩
  · exact ⟨1,a⟩
  exact ⟨2,a⟩

/-- A single return covers all representatives, so without the
anchored pattern each of the six signed parts has room for one. -/
theorem intoSix [Nonempty X] (k : Blue b) (no : ¬ AnchoredAlternation M b) :
    Nonempty (Index M b ↪ Fin 3 × Bool) := by
  classical
  obtain ⟨w,h⟩ := coveringTriple M
  choose t hit using fun i : Index M b ↦ h (pick i)
  let d (i : Index M b) := (pick i).L (w (t i))
  let label (i : Index M b) := (t i,decide (d i = 1))
  refine ⟨⟨label,fun i j e ↦ ?_⟩⟩
  have u : t i = t j := congrArg Prod.fst e
  have v : d i = 1 ↔ d j = 1 := by simpa [label] using congrArg Prod.snd e
  have ri : Red (d i) := hit i
  have rj : Red (d j) := hit j
  apply uniqueEarlier k no i j (w (t j)) ri _ (show d j = d i from by unfold Red at *; omega)
  rw [← u]

theorem sixBound [Nonempty X] (k : Blue b) (no : ¬ AnchoredAlternation M b)
    [Fintype (Index M b)] : Fintype.card (Index M b) ≤ 6 := by
  obtain ⟨e⟩ := intoSix k no
  exact (Fintype.card_le_of_injective e e.injective).trans (by decide)

end
end EndColumn
end RACatalog.S0N2.RA79
