/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossMarks
public import Solution.Theory.RA79.Conditional

/-!
# Joint witnesses at a crossing missed in one or both orders

The path and chord are realized on the same coupling. This allows
generic tests at all three marginals simultaneously, including tests
on targets selected at ordinary samples of the endpoints.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L W : Ultrafilter X}

/-- Take the blue order from L to H and request a red path in the other direction. -/
theorem crossingPath (k : Blue b) (s : Red d) (a : first M H L = d)
    (c : first M L H = b) : ∃ Z, Escapes Z ∧ JointPath M H L Z (7 - b) d := by
  have j : Joint M H L (7 - b) := by
    have t := (separate M L H).reverse
    rwa [c,show code.conv b = 7 - b by rcases k with rfl|rfl <;> decide] at t
  have bad : code.cyc d d d ≠ true := by rcases s with rfl|rfl <;> decide
  obtain ⟨Z,m⟩ := j.path (b := d) (by rcases s with rfl|rfl <;> decide)
    (by rcases s with rfl|rfl <;> rcases k with rfl|rfl <;> decide)
  refine ⟨Z,fun z ↦ ?_,m⟩
  by_contra h
  have fixed : ∀ᶠ w in Z, z = w :=
    (Ultrafilter.eventually_not.mpr h).mono fun _ t ↦ not_ne_iff.mp t
  obtain ⟨x,_,_,t,_,rfl,_,xz,_⟩ :=
    m.sample (read M H L) (Eventually.of_forall fun _ ↦ trivial) fixed
  obtain ⟨_,y,_,_,xy,rfl,_,_,zy⟩ := m.sample (Eventually.of_forall fun _ ↦ trivial) t fixed
  apply bad
  have u := M.cyc x y z
  rwa [xz,zy,xy,a] at u

/-- Data common to the two partner tests and the final two-miss test. -/
structure HiddenPair (M : code.Rep X) (H L W : Ultrafilter X) (b d : ℕ) : Prop where
  hi : AtEnd M b H
  lo : AtEnd M (7 - b) L
  forward : first M H L = 7 - b
  backward : first M L H = b
  path : JointPath M H L W d b
  free : Escapes W
  left : first M H W = 3 - d
  right : first M L W = d

theorem hiddenOfPath (k : Blue b) (s : Red d) (h : AtEnd M b H) (l : AtEnd M (7 - b) L)
    (path : JointPath M H L W d b) (a : first M H L = 7 - b) (c : first M L H = b) :
    HiddenPair M H L W b d := by
  obtain ⟨j,hw,wl⟩ := path.sides
  have free := wl.escapesLeft k l
  have red (P : Ultrafilter X) (u : first M P H = b) (v : first M P L = 7 - b) :
      Red (first M P W) := by
    have t := hw.before P
    have g := wl.before P
    rw [u] at t
    rw [v] at g
    rcases mark_cases M P k free with r|e|e
    · exact r
    · rw [e] at g
      rcases k with rfl|rfl <;> contradiction
    · rw [e] at t
      rcases k with rfl|rfl <;> contradiction
  have x := red H ((h.colour H).resolve_left (noSelf M H)) a
  have y := red L c ((l.colour L).resolve_left (noSelf M L))
  have z := red_cycle s y x (j.after W)
  exact ⟨h,l,a,c,path,free,z.2,z.1.symm⟩

theorem hiddenPair (k : Blue b) (s : Red d) (h : AtEnd M b H) (l : AtEnd M (7 - b) L)
    (j : Joint M H L d) (a : first M H L = 7 - b) (c : first M L H = b) :
    ∃ W, HiddenPair M H L W b d := by
  obtain ⟨W,path⟩ := j.path (b := b) (by rcases k with rfl|rfl <;> decide)
    (by rcases s with rfl|rfl <;> rcases k with rfl|rfl <;> decide)
  exact ⟨W,hiddenOfPath k s h l path a c⟩

end RACatalog.S0N2.RA79.PairSamples
