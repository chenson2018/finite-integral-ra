/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonOrdered
public import Solution.Theory.RA79.HexagonOpposite
public import Solution.Theory.RA79.HexagonStar
public import Solution.Theory.RA79.PathWidth

/-!
# Uniform signs around an induced six-cycle

The ordered comparison at one edge fixes the direction on the entire cycle.
Rotating and exchanging the ends rules out any other joint comparison on
its edges. These signs can be realized simultaneously on six rectangles.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d e : ℕ} {H L : Fin 3 → Ultrafilter X}

namespace CrossingGraph

/-- Shift the low indices so the missing chord at Hᵢ goes to Lᵢ₊₁. -/
theorem HasSix.hexagon (six : HasSix M b) (k : Blue b) :
    ∃ H L, Hexagon M b H L := by
  obtain ⟨f,g,edges⟩ := six
  choose P p using fun i ↦ inhabited (f i)
  choose Q q using fun i ↦ inhabited (g i)
  refine ⟨P,(fun j ↦ Q (j + 2)),fun i ↦ (p i).1,fun j ↦ (q _).1,?_⟩
  intro i j
  rw [← adj_iff k (p i) (q (j + 2)),edges]
  exact (by decide : ∀ i j : Fin 3, (i ≠ j + 2) ↔ j ≠ i + 1) i j

end CrossingGraph

namespace Hexagon

theorem signs (c : Hexagon M b H L) (k : Blue b) :
    ∃ d, Red d ∧ Signs M H L d := by
  have r := (c.diagonal 0).redFirst k (c.high 0) (c.low 0)
  exact ⟨_,r,c.oriented k r rfl⟩

theorem noHigh (c : Hexagon M b H L) (k : Blue b) {P : Ultrafilter X}
    (h : AtEnd M b P) (a : ∀ i, JointRed M P (L i)) : False := by
  obtain ⟨_,r,s⟩ := c.signs k
  exact c.noStar k r s h a

theorem noLow (c : Hexagon M b H L) (k : Blue b) {Q : Ultrafilter X}
    (l : AtEnd M (7 - b) Q) (a : ∀ i, JointRed M (H i) Q) : False :=
  (c.swap k).noHigh (br k) l fun i ↦ (a (i + 1)).symm

/-- Only the seed label is possible jointly at the first edge. -/
theorem seed (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (t : first M (H 0) (L 0) = d) (j : Joint M (H 0) (L 0) e) : e = d := by
  have : Nonempty X := ⟨((c.high 0 ∅).exists.choose)⟩
  have a := JointRed.all k (jointSeparation M k) (c.high 0) (c.low 0) (c.diagonal 0) j
  by_contra ne
  have eq : e = 3 - d := by unfold Red at a r; omega
  exact c.noOpposite k r (c.oriented k r t) (eq ▸ j)

theorem diagonalLabel (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) (i : Fin 3) (j : Joint M (H i) (L i) e) : e = d := by
  apply (c.rotate i).seed k r
  · simpa only [add_zero] using s.hl i
  simpa only [add_zero] using j

theorem forwardLabel (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) (i : Fin 3) (j : Joint M (L i) (H (i + 1)) e) : e = d :=
  (c.swap k).diagonalLabel (br k) r ((c.swap k).oriented (br k) r (s.forward 0)) i j

theorem backLabel (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) (i : Fin 3) (j : Joint M (H (i + 1)) (L i) e) : e = 3 - d := by
  have : Nonempty X := ⟨((c.high 0 ∅).exists.choose)⟩
  have u := JointRed.all k (jointSeparation M k) (c.high _) (c.low _) (c.step i) j
  have t := c.forwardLabel k r s i (j.revRed u)
  unfold Red at u r
  omega

theorem label (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) {i j : Fin 3} (edge : j ≠ i + 1)
    (p : Joint M (H i) (L j) e) : e = if i = j then d else 3 - d := by
  split
  · subst i
    exact c.diagonalLabel k r s _ p
  next ne =>
    have eq := (by decide : ∀ i j : Fin 3, j ≠ i + 1 → i ≠ j → i = j + 1) i j edge ne
    subst i
    exact c.backLabel k r s j p

/-- If a label is forced under every coupling, it holds on a rectangle. -/
theorem forcedRectangle {P Q : Ultrafilter X} (force : ∀ e, Joint M P Q e → e = d) :
    ∀ᶠ p in (P : Filter X) ×ˢ (Q : Filter X), M.L p.1 p.2 = d := by
  by_contra bad
  let F := (P : Filter X) ×ˢ (Q : Filter X)
  let G := F ⊓ principal {p | M.L p.1 p.2 ≠ d}
  have often : ∃ᶠ p in F, M.L p.1 p.2 ≠ d :=
    fun h ↦ bad (h.mono fun _ t ↦ not_not.mp t)
  have : G.NeBot := frequently_iff_neBot.mp often
  let D := Ultrafilter.of G
  have sub : (D : Filter _) ≤ F := (Ultrafilter.of_le G).trans inf_le_left
  have fst : D.map Prod.fst = P := Ultrafilter.eq_of_le (tendsto_fst.mono_left sub)
  have snd : D.map Prod.snd = Q := Ultrafilter.eq_of_le (tendsto_snd.mono_left sub)
  have neq : ∀ᶠ p : X × X in D, M.L p.1 p.2 ≠ d :=
    (Ultrafilter.of_le G) (mem_inf_principal.mpr (Eventually.of_forall fun _ t ↦ t))
  obtain ⟨a,t⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ p : X × X in D, ∃ a : Fin 5, M.L p.1 p.2 = a.val from
      Eventually.of_forall fun p ↦ ⟨⟨_,M.lt _ _⟩,rfl⟩)
  obtain ⟨_,h,n⟩ := (t.and neq).exists
  exact n (h.trans (force a.val ⟨D,fst,snd,t⟩))

/-- One set in each of the six probes suffices for the whole cycle. -/
theorem uniform (c : Hexagon M b H L) (k : Blue b) (r : Red d) (s : Signs M H L d) :
    ∃ A B : Fin 3 → Set X, (∀ i, A i ∈ H i) ∧ (∀ j, B j ∈ L j) ∧
      ∀ i j, j ≠ i + 1 → ∀ x ∈ A i, ∀ y ∈ B j, M.L x y = if i = j then d else 3 - d := by
  have rect (i j : Fin 3) :
      ∀ᶠ p in (H i : Filter X) ×ˢ (L j : Filter X),
        j ≠ i + 1 → M.L p.1 p.2 = if i = j then d else 3 - d := by
    by_cases edge : j ≠ i + 1
    · have g := forcedRectangle (M := M) (P := H i) (Q := L j)
        (d := if i = j then d else 3 - d) (fun _ ↦ c.label k r s edge)
      exact g.mono fun _ t _ ↦ t
    exact Eventually.of_forall fun _ n ↦ (edge n).elim
  choose A ha B hb pair using fun i j ↦ eventually_prod_iff.mp (rect i j)
  refine ⟨fun i ↦ {x | ∀ j, A i j x},fun j ↦ {y | ∀ i, B i j y},
    fun i ↦ eventually_all.mpr (ha i),fun j ↦ eventually_all.mpr (fun i ↦ hb i j),?_⟩
  exact fun i j e _ u _ v ↦ pair i j (u j) (v i) e

end Hexagon
end RACatalog.S0N2.RA79.PairSamples
