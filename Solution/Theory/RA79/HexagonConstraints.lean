/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonFrame
public import Solution.Theory.RA79.HexagonPoint
import Mathlib.Tactic.FinCases

/-!
# Ordinary profiles on the eight classes of a six-cycle frame

Each coordinate records every label obtained by varying the probe in
its class. In the separator rule the two blue labels fix the endpoints.
The sign at that one separator must work for every target of that sign.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d v w : ℕ} {F : Frame M b d}
  {x y : X} {i : Fin 8} {j : Fin 6}

def Has (F : Frame M b d) (x : X) (i : Fin 8) (v : ℕ) :=
  ∃ U ∈ F.cell i, first M (pure x) U = v

theorem Normal.nonempty (t : F.Normal) (x : X) (i : Fin 8) :
    ∃ v, F.Has x i v :=
  ⟨_,F.point i,t.self i,rfl⟩

theorem Has.colour (u : F.Has x i v) : Red v ∨ v = side b i := by
  obtain ⟨U,h,rfl⟩ := u
  exact h.1.colour (pure x)

theorem Normal.nonemptyClause (t : F.Normal) (r : Red d) (x : X) (i : Fin 8) :
    ¬F.Has x i d → ¬F.Has x i (3 - d) → ¬F.Has x i (side b i) → False := by
  obtain ⟨a,u⟩ := t.nonempty x i
  intro f g h
  rcases u.colour with s|e
  · exact Rules.splitRed r s (fun e ↦ f (e ▸ u)) (fun e ↦ g (e ▸ u))
  exact h (e ▸ u)

section Signed
variable (k : Blue b) (cover : ∀ U, AtEnd M b U ∨ AtEnd M (7 - b) U → ∃ i, U ∈ F.cell i)
include k cover

theorem signed (x : X) (v : ℕ) (r : Red v) :
    (∃ i, side b i = b ∧ F.Has x i v) ∧
    (∃ i, side b i = 7 - b ∧ F.Has x i v) := by
  obtain ⟨P,_,_,_,p⟩ := Hexagon.target M x (br k) r
  obtain ⟨Q,_,_,_,q⟩ := Hexagon.target M x k r
  obtain ⟨i,h⟩ := cover P (.inl (p.backTarget k))
  obtain ⟨j,l⟩ := cover Q (.inr q.target)
  refine ⟨⟨i,?_,P,h,p.sign⟩,⟨j,?_,Q,l,q.sign⟩⟩
  · exact ((h.1.colour P).resolve_left (noSelf M P)).symm.trans
      (((p.backTarget k).colour P).resolve_left (noSelf M P))
  exact ((l.1.colour Q).resolve_left (noSelf M Q)).symm.trans
    ((q.target.colour Q).resolve_left (noSelf M Q))

theorem signedHigh (x : X) (v : ℕ) (s : Red v) :
    ¬F.Has x 0 v → ¬F.Has x 1 v → ¬F.Has x 2 v → ¬F.Has x 6 v → False := by
  obtain ⟨i,a,u⟩ := (signed k cover x v s).1
  intro n₀ n₁ n₂ n₆
  fin_cases i
  · exact n₀ u
  · exact n₁ u
  · exact n₂ u
  · exact Rules.neqB k a.symm
  · exact Rules.neqB k a.symm
  · exact Rules.neqB k a.symm
  · exact n₆ u
  exact Rules.neqB k a.symm

theorem signedLow (x : X) (v : ℕ) (s : Red v) :
    ¬F.Has x 3 v → ¬F.Has x 4 v → ¬F.Has x 5 v → ¬F.Has x 7 v → False := by
  obtain ⟨i,a,u⟩ := (signed k cover x v s).2
  intro n₃ n₄ n₅ n₇
  fin_cases i
  · exact Rules.neqB k a
  · exact Rules.neqB k a
  · exact Rules.neqB k a
  · exact n₃ u
  · exact n₄ u
  · exact n₅ u
  · exact Rules.neqB k a
  exact n₇ u

end Signed

theorem noExternal
    (separateExt : ∀ (x : X) P Q, P ∈ F.cell 6 → Q ∈ F.cell 7 →
      Red (first M (pure x) P) → Red (first M (pure x) Q) → False)
    (u : F.Has x 6 v) (z : F.Has x 7 w) (r : Red v) (s : Red w) : False := by
  obtain ⟨P,p,rfl⟩ := u
  obtain ⟨Q,q,rfl⟩ := z
  exact separateExt x P Q p q r s

theorem six_le_eight : 6 ≤ 8 := by decide

section Table
variable (table : ∀ i (j : Fin 6) P Q,
  P ∈ F.cell i → Q ∈ F.cell (Fin.castLE six_le_eight j) → first M P Q = value b d i j)
include table

theorem ordered (u : F.Has x i v) (z : F.Has x (Fin.castLE six_le_eight j) w) :
    code.cyc v (value b d i j) w = true := by
  obtain ⟨P,p,rfl⟩ := u
  obtain ⟨Q,q,rfl⟩ := z
  rw [← table i j P Q p q]
  exact triangle M (pure x) P Q

theorem orderedClause (x : X) (i : Fin 8) (j : Fin 6) (v w : ℕ)
    (bad : code.cyc v (value b d i j) w = false) :
    F.Has x i v → F.Has x (Fin.castLE six_le_eight j) w → False := by
  intro u z
  have a := ordered table u z
  rw [bad] at a
  contradiction

end Table

section Separator
variable (k : Blue b)
  (table : ∀ i (j : Fin 6) P Q,
    P ∈ F.cell i → Q ∈ F.cell (Fin.castLE six_le_eight j) → first M P Q = value b d i j)
include k table

theorem separator (i j : Fin 6)
    (hi : side b (Fin.castLE six_le_eight i) = b)
    (lo : side b (Fin.castLE six_le_eight j) = 7 - b)
    (edge : Red (value b d (Fin.castLE six_le_eight i) j))
    (u : F.Has x (Fin.castLE six_le_eight i) b)
    (z : F.Has x (Fin.castLE six_le_eight j) (7 - b)) :
    ∃ v, Red v ∧ ∀ a, F.Has x a v →
      (side b a = b → Red (value b d a i)) ∧
      (side b a = 7 - b → Red (value b d a j)) := by
  obtain ⟨H,h,xh⟩ := u
  obtain ⟨L,l,xl⟩ := z
  have p : AtEnd M b H := hi ▸ h.1
  have q : AtEnd M (7 - b) L := lo ▸ l.1
  have red : Red (first M H L) := by rw [table _ j H L h l]; exact edge
  obtain ⟨W,s⟩ := orderedSeparator k p q red
  have mark : Red (first M (pure x) W) := by
    rcases mark_cases M (pure x) k s.free with t|t|t
    · exact t
    · exact (rb (opposite_marks (br k) q (t.trans (bd k).symm) s.right) (br k) xl).elim
    exact (rb (opposite_marks k p t s.left) k xh).elim
  have win := (s.arch k).window k
  refine ⟨_,mark,?_⟩
  rintro a ⟨U,m,e⟩
  constructor
  · intro ha
    have high : AtEnd M b U := ha ▸ m.1
    have t := win.mark k mark high rfl e
    rw [← table a i U H m h]
    exact opposite_marks k p t s.left
  intro la
  have low : AtEnd M (7 - b) U := la ▸ m.1
  have t := (win.flip k).mark (br k) mark low rfl e
  rw [← table a j U L m l]
  exact opposite_marks (br k) q t s.right

end Separator

theorem separatorClause (k : Blue b) (r : Red d)
    (table : ∀ i (j : Fin 6) P Q,
      P ∈ F.cell i → Q ∈ F.cell (Fin.castLE six_le_eight j) → first M P Q = value b d i j)
    (x : X) (i j : Fin 6) (a z : Fin 8)
    (hi : side b (Fin.castLE six_le_eight i) = b)
    (lo : side b (Fin.castLE six_le_eight j) = 7 - b)
    (edge : Red (value b d (Fin.castLE six_le_eight i) j))
    (badA : (side b a = b → Blue (value b d a i)) ∧
      (side b a = 7 - b → Blue (value b d a j)))
    (badZ : (side b z = b → Blue (value b d z i)) ∧
      (side b z = 7 - b → Blue (value b d z j))) :
    F.Has x (Fin.castLE six_le_eight i) b →
    F.Has x (Fin.castLE six_le_eight j) (7 - b) →
    F.Has x a d → F.Has x z (3 - d) → False := by
  intro u v ha hz
  obtain ⟨s,t,g⟩ := separator k table i j hi lo edge u v
  have bad (l : Fin 8) (m : F.Has x l s)
      (n : (side b l = b → Blue (value b d l i)) ∧
        (side b l = 7 - b → Blue (value b d l j))) : False := by
    have ends : side b l = b ∨ side b l = 7 - b := by
      fin_cases l <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases ends with e|e
    · exact rb ((g l m).1 e) (n.1 e) rfl
    exact rb ((g l m).2 e) (n.2 e) rfl
  exact Rules.splitRed r t (fun e ↦ bad a (e.symm ▸ ha) badA)
    (fun e ↦ bad z (e.symm ▸ hz) badZ)

/-- Use the same probe to read a compatible label at the other point. -/
theorem Has.forward (u : F.Has x i v) (y : X) :
    ∃ w, F.Has y i w ∧ code.cyc (M.L x y) w v = true := by
  obtain ⟨P,p,rfl⟩ := u
  refine ⟨_,⟨P,p,rfl⟩,?_⟩
  rw [← firstPurePure]
  exact triangle M (pure x) (pure y) P

theorem Has.backward (u : F.Has y i w) (x : X) :
    ∃ v, F.Has x i v ∧ code.cyc (M.L x y) w v = true := by
  obtain ⟨P,p,rfl⟩ := u
  refine ⟨_,⟨P,p,rfl⟩,?_⟩
  rw [← firstPurePure]
  exact triangle M (pure x) (pure y) P

end RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
