/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailUpper

/-!
# Independence of iterated returns

If two points with both tails are red neighbours, one can return through
a blue midpoint in either direction, avoiding red edges to any finite
sample of points with both tails. If even one of these midpoints itself
has both tails, the opposite return contradicts the square diagonal rule.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion

variable {X : Type*} {M : code.Rep X} {b : ℕ} {L W A : X → Prop} {p x : X}
  (k : Blue b) (ind : Independent M W) (apart : ∀ q, L q → ¬ W q)
include k ind apart

theorem returnMid (a : Both M L W b x) (r : Red (M.L p x))
    (tail : ∃ t, W t ∧ M.L p t = M.L p x ∧
      ∀ h, M.L p h = M.L p x → M.L t h = b → W h ∧
        ∀ q, M.L h q = b → M.L q p = b → A q)
    (inside : ∀ q, A q → L q) (F : Finset X) :
    ∃ q, A q ∧ M.L x q = b ∧ M.L q p = b ∧
      ∀ y ∈ F, Both M L W b y → ¬ Red (M.L y q) := by
  classical
  obtain ⟨t,_,pt,late⟩ := tail
  obtain ⟨h,q,_,hi,ph,th,_,hq,qp,avoid'⟩ := upperContacts k ind apart r pt
    (fun h ph th ↦ ⟨(late h ph th).1,fun q e f ↦ inside q ((late h ph th).2 q e f)⟩)
    (insert x F)
  have xh := (hi x (by simp)).resolve_left (comparable M r rfl ph)
  have xq := step M k xh hq (avoid' x (by simp) a).1
  exact ⟨q,(late h ph th).2 q hq qp,xq,qp,fun y i m ↦
    (avoid' y (Finset.mem_insert_of_mem i) m).1⟩

theorem noRedBoth (ap : A p) (ax : Both M L W b x)
    (closed : ∀ y, A y → Both M L W b y ∧
      ∀ d, Red d → ∃ t, W t ∧ M.L y t = d ∧
        ∀ h, M.L y h = d → M.L t h = b → W h ∧
          ∀ q, M.L h q = b → M.L q y = b → A q)
    (inside : ∀ y, A y → L y) : ¬ Red (M.L p x) := by
  intro r
  obtain ⟨q,m,xq,qp,_⟩ := returnMid k ind apart ax r ((closed p ap).2 _ r) inside ∅
  have s := reverseRed M r
  obtain ⟨u,_,pu,ux,avoid'⟩ := returnMid k ind apart (closed p ap).1 s (ax _ s)
    (fun _ h ↦ h) {q}
  exact avoid' q (by simp) (closed q m).1 (diagonal M k qp pu ux xq)

theorem independentIteration {H : X → Prop} (cov : ∀ x, L x ∨ H x ∨ W x)
    (cut : ∀ x y, H x → L y → M.L x y ≠ b)
    {y z} (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z)
    (four : ¬ ColoursOn M H 3) :
    ∃ G : Finset X, Set.Infinite {p | Between M L W b G p} ∧
      Independent M (Between M L W b G) ∧
      ∀ p, Between M L W b G p → ∀ q, Both M L W b q → ¬ Red (M.L p q) := by
  obtain ⟨G,inf,closed⟩ := iteration k cov cut ind lx c hx hz nz four
  have rule (p) (a : Between M L W b G p) (q) (m : Both M L W b q) :=
    noRedBoth k ind apart a m closed (fun _ t ↦ t.1)
  exact ⟨G,inf,fun p q a t ↦ rule p a q (closed q t).1,rule⟩

end RACatalog.S0N2.RA79.IndependentCut
