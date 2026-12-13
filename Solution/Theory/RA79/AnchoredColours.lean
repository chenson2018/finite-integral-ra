/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.AnchoredAlternation
public import Solution.Theory.RA79.EndTargetMaps

/-!
# Alternating colours with simultaneous finite anchors

This is the infinite step of the separate
`unsigned_anchors` calculation. One common set of points works for
all finite tests. Every finite subset of that set has a signed anchor.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {b a : ℕ}

/-- One set D works across tests. The anchor can depend on the finite subset. -/
def AnchoredColours (M : code.Rep X) (b a : ℕ) :=
  ∃ (D : X → Prop) (z : X) (r : ℕ), Red r ∧
    (∀ E : Finset X, (∀ x ∈ E, D x) → ∃ p, ∀ x ∈ E, M.L x p = a) ∧
    ∀ F : Finset X, ∃ x y : ℕ → X,
      (∀ i, D (x i) ∧ D (y i) ∧ Extreme M F b (x i) ∧ Extreme M F b (y i)) ∧
      (∀ i, M.L z (x i) = r ∧ M.L z (y i) = b ∧ M.L (x i) (y i) = b) ∧
      ∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (x i) (y j) = b ∧
        M.L (y i) (x j) = b ∧ M.L (y i) (y j) = b

namespace EndColumn
variable {s t w : Probe M}

private theorem fromHit (k : Blue b) (r : Red a) (f : Far s b) (g : Far t b)
    (u : s.L w = a) (v : t.L w = a) {z : X} (h : s.support z) (e : ¬ t.support z) :
    AnchoredColours M b a := by
  obtain ⟨_,l,m⟩ := ((read s z).and h).exists
  have d : Red (col s z) := l ▸ m
  have o : col t z = b := (values g (atPoint M z)).resolve_left
    (fun red ↦ e ((read t z).mono fun _ eq ↦ eq.symm ▸ red))
  let D (x : X) := ∀ᶠ j in U X, M.L x (w.val j) = a
  refine ⟨D,z,_,d,?_,fun F ↦ ?_⟩
  · intro E all
    have test : ∀ᶠ j in U X, ∀ x ∈ E, M.L x (w.val j) = a :=
      (eventually_all_finset E).mpr all
    obtain ⟨i,y⟩ := test.exists
    exact ⟨_,y⟩
  · let S (x : X) := D x ∧ Extreme M F b x
    have many (q : Probe M) (hi : Far q b) (l : q.L w = a) :
        ∀ᶠ i in U X, S (q.val i) :=
      ((labels q w).mono fun _ y ↦ y.mono fun _ j ↦ j.trans l).and (hi F)
    obtain ⟨x,y,p,c,t⟩ := interleaveOn k f g (fun j ↦ distinct j r u v)
      (fun j ↦ distinct j r v u) z S (many _ f u) (many _ g v)
    rw [o] at c
    exact ⟨x,y,fun i ↦ ⟨(p i).1.1,(p i).2.1,(p i).1.2,(p i).2.2⟩,c,t⟩

/-- A common later red sign on probes with different unsigned supports
gives the anchored red–blue pattern in the original network. -/
theorem anchoredColours (k : Blue b) (r : Red a) (f : Far s b) (g : Far t b)
    (u : s.L w = a) (v : t.L w = a) (ne : s.support ≠ t.support) : AnchoredColours M b a := by
  by_contra no
  apply ne
  funext z
  exact propext ⟨fun h ↦ by_contra fun e ↦ no (fromHit k r f g u v h e),
    fun h ↦ by_contra fun e ↦ no (fromHit k r g f v u h e)⟩

end EndColumn
end RACatalog.S0N2.RA79
