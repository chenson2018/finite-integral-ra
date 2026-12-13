/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Deletion

/-! # Triangle rules for sampling in a prescribed order -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion

/-- The row is sampled before the column. For a pair sampled together
we keep a separate relation, since the two colours can differ. -/
structure OrderedTable (Y : Type*) where
  L : Y → Y → ℕ
  joint : Y → Y → ℕ → Prop
  fresh : Y → Prop
  reflecting : Y → ℕ → Prop
  marked : Y → ℕ → Prop
  reflect : ∀ {x y k}, reflecting x k → fresh y → Red (L x y) → Red (L y x)
  contact : ∀ {x y k}, marked x k → reflecting y k → Red (L x y) → Red (L y x)
  advance : ∀ {a b c k}, Blue k → L a b = k → L b c = k → ¬ Red (L a c) → L a c = k
  cycle : ∀ {a b c}, Red (L a b) → Red (L a c) → Red (L b c) →
    L a c = 3 - L a b ∧ L b c = L a b
  early : ∀ {a b c d}, Red d → joint a b d → Red (L a c) → Red (L b c) →
    L a c = 3 - d ∧ L b c = d
  late : ∀ {a b c d}, Red d → joint b c d → Red (L a b) → Red (L a c) →
    L a b = d ∧ L a c = 3 - d
  blue : ∀ {a b c k}, Blue k → L a b = k → L b c = k → L a c = 7 - k → False
  back : ∀ {a b c}, fresh b → fresh c → Red (L a b) → Red (L a c) → Red (L b c) → Red (L b a)

namespace OrderedTable
variable {Y : Type*} {g : OrderedTable Y} {a b c : Y} {d k : ℕ}

abbrev Hit (g : OrderedTable Y) (a b : Y) := Red (g.L a b)

/-- Both ordered labels on an edge. -/
structure Arrow (g : OrderedTable Y) (d : ℕ) (a b : Y) : Prop where
  red : Red d
  fwd : g.L a b = d
  rev : g.L b a = 3 - d

theorem Arrow.hit (e : g.Arrow d a b) : g.Hit a b := by unfold Hit; rw [e.fwd]; exact e.red
theorem Arrow.flip (e : g.Arrow d a b) : g.Arrow (3 - d) b a :=
  ⟨rr e.red,e.rev,by rw [rd e.red,e.fwd]⟩

/-- The consequences of sampling the first end and middle together.
Here k is the blue label from the marker to its centre. -/
structure Turn (g : OrderedTable Y) (k : ℕ) (a b p : Y) : Prop where
  blue : Blue k
  first : g.fresh a
  last : g.fresh b
  marker : g.fresh p
  left : g.reflecting a (7 - k)
  right : g.reflecting b k
  middle : g.marked p k
  diag : g.L p p = k
  extreme : ∀ x, ¬ g.Hit x b → g.L x b = k
  lastSelf : ¬ g.Hit b b
  self : ¬ g.Hit a a
  inner : g.Hit a p
  centre : g.Hit p a
  leaf : ¬ g.Hit p b
  outer : ¬ g.Hit b p
  cover : ∀ x, g.Hit x a ∨ g.Hit x b ∨ g.Hit x p
  exclude : ∀ x, g.Hit x a → g.Hit x b → ¬ g.Hit x p
  up : ∀ x, ¬ g.Hit x b → ¬ g.Hit x p → g.L x p = k
  down : ∀ x, ¬ g.Hit x a → ¬ g.Hit x p → g.L x p = 7 - k
  bend : ∀ {d}, Red d → ∃ z, g.joint p z d ∧ g.joint z a d
  direction : ∀ {x}, g.fresh x → g.Hit x b → g.Hit x p → g.L x p = 3 - g.L x b

end OrderedTable
end RACatalog.S0N2.RA79
