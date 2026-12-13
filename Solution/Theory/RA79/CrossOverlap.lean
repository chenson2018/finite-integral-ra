/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SilentPairs

/-!
# Red arrows forced by overlaps of three supports

A mixed return gives three columns covering all rows by red entries.
Consider rows P and Q hitting different pairs of these columns. When
the signs on the common column differ, even joint samples of P and Q
are forced to be red in a specified direction.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {A B C H L W P Q : Ultrafilter X} {a b c d : ℕ}

def CoversRows (M : code.Rep X) (A B C : Ultrafilter X) :=
  ∀ R, Red (first M R A) ∨ Red (first M R B) ∨ Red (first M R C)

theorem Mixed.coversRows (m : Mixed M H L W b a) (k : Blue b)
    (hi : AtEnd M b H) : CoversRows M H L W := by
  intro R
  have r := rangeFirst (m.escapes k hi) M R
  by_cases h : first M R W = b
  · exact .inr (.inl (m.belowHits k h))
  by_cases l : first M R W = 7 - b
  · exact .inl (m.aboveHits k hi l)
  right; right
  unfold Red
  unfold Blue at k
  omega

theorem CoversRows.rotate (h : CoversRows M A B C) : CoversRows M B C A := by
  intro R
  have := h R
  tauto

theorem CoversRows.swap (h : CoversRows M A B C) : CoversRows M B A C := by
  intro R
  have := h R
  tauto

private theorem Joint.avoids (h : Joint M P Q d) (r : Red d) (u : first M P A = d) :
    ¬ Red (first M Q A) := by
  have t := h.after A
  rw [u] at t
  rintro (e|e) <;> rw [e] at t <;> rcases r with rfl|rfl <;> contradiction

/-- A two-step red witness avoids both outer supports and must hit the third. -/
theorem CoversRows.exclusive (h : CoversRows M A B C) (r : Red d)
    (pa : first M P A = d) (qb : first M Q B = 3 - d)
    (e : Joint M P Q c) (nz : c ≠ 0) (miss : c ≠ d) :
    ∃ R, Joint M P R d ∧ Joint M Q R (3 - d) ∧
      ¬ Red (first M R A) ∧ ¬ Red (first M R B) ∧ Red (first M R C) := by
  have lt : c < 5 := by
    obtain ⟨D,_,_,v⟩ := e
    obtain ⟨u,t⟩ := v.exists
    exact t ▸ M.lt u.1 u.2
  have ok : code.cyc d (code.conv (3 - d)) c = true := by
    have f : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases r with rfl|rfl <;> rcases f with rfl|rfl|rfl|rfl <;> first | contradiction | decide
  obtain ⟨R,p,q⟩ := e.witness (a := d) (b := 3 - d)
    (by change d < 5; unfold Red at r; omega)
    (by change 3 - d < 5; omega) ok
  have u := p.avoids r pa
  have v := q.avoids (rr r) qb
  exact ⟨_,p,q,u,v,((h R).resolve_left u).resolve_left v⟩

theorem CoversRows.forced (h : CoversRows M A B C) (r : Red d)
    (pa : first M P A = d) (pc : first M P C = 3 - d)
    (qb : first M Q B = 3 - d) (qc : first M Q C = d)
    (e : Joint M P Q c) : c = d := by
  have t := e.after C
  rw [pc,qc] at t
  have nz : c ≠ 0 := by
    rintro rfl
    rcases r with rfl|rfl <;> contradiction
  by_contra miss
  obtain ⟨R,p,q,_,_,red⟩ := h.exclusive r pa qb e nz miss
  have u := p.after C
  have v := q.after C
  rw [pc] at u
  rw [qc] at v
  rcases red with f|f <;> rw [f] at u v <;> rcases r with rfl|rfl <;> contradiction

end RACatalog.S0N2.RA79.PairSamples
