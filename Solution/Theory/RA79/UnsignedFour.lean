/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiveColours

/-! # Profiles and witnesses with four unsigned columns at each end

Rows record the targets of the two red signs at each end. A mark records the
labels to the middle points of two returns, possibly the same return twice.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.Four
open PageCover.Probe

abbrev Side := Fin 4 × Fin 4
abbrev Row := Side × Side
abbrev Array4 := Fin 8 → Row
abbrev E := Fin 4 × Fin 4
abbrev Mark := Fin 5 × Fin 5

def hi (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩
def lo (i : Fin 4) : Fin 8 := ⟨4 + i.val, by omega⟩

def hits (x : Side) (i : Fin 4) : Bool := x.1 == i || x.2 == i

def mixed (g : Array4) (e : E) : Bool :=
  hits (g (hi e.1)).2 e.2 || hits (g (lo e.2)).1 e.1

def arrow (x y : Side) : Bool := x.1 != y.1 && x.2 != y.2 && x.1 != y.2

def onSide (x y : Side) (c : Fin 5) : Bool :=
  if c = 1 then arrow x y else if c = 2 then arrow y x else true

def onRow (x y : Row) (c : Fin 5) : Bool :=
  onSide x.1 y.1 c && onSide x.2 y.2 c

def fits (g : Array4) (x : Row) : Bool :=
  onRow x (g (hi x.1.1)) 1 && onRow x (g (hi x.1.2)) 2 &&
  onRow x (g (lo x.2.1)) 1 && onRow x (g (lo x.2.2)) 2

def req (x : Row) (k : Fin 8) (c : Fin 5) : Bool :=
  let p := if k.val < 4 then x.1 else x.2
  let j : Fin 4 := ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
  if c = 1 then p.1 == j else if c = 2 then p.2 == j
  else c == (if k.val < 4 then 3 else 4) && !(hits p j)

def allowed (x : Row) (e : E) (c : Fin 5) : Bool :=
  c != 0 && (c != 3 || hits x.2 e.2) && (c != 4 || hits x.1 e.1)

def allowedMark (x : Row) (e f : E) (r : Mark) : Bool :=
  allowed x e r.1 && allowed x f r.2 && (e != f || r.1 == r.2)

def ok (c : Fin 5) (r s : Mark) : Bool :=
  tri5 c s.1 r.1 && tri5 c s.2 r.2

/-- The live marks are those occurring at ordinary points. For every required
edge to an extreme profile we use one actual endpoint. It must admit witnesses
for every allowed pair of diversity labels. -/
def Feasible (g : Array4) : Prop :=
  ∀ e f : E, mixed g e = true → mixed g f = true →
    ∃ live : Row → Mark → Prop,
      (∀ k, ∃ r, live (g k) r) ∧
      (∀ x r, live x r → allowedMark x e f r = true ∧ fits g x = true) ∧
      (∀ x r, live x r → ∀ k c, req x k c = true →
        ∃ s, live (g k) s ∧ ok c r s = true ∧
          ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → tri5 c b a = true →
            ∃ z t, live z t ∧ onRow x z a = true ∧ onRow (g k) z b = true ∧
              ok a r t = true ∧ ok b s t = true)

end RACatalog.S0N2.RA79.UnsignedEnd.Four
