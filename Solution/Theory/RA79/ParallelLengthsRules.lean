/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedRetained
public import Solution.Theory.RA79.Arrows
public import Solution.Theory.RA79.CrossGraph
public import Solution.Theory.RA79.DirectedTenRules

/-!
# Parallel path tests at a fixed row

The two intermediate points agree with the prescribed row on the initial
list of columns. The chord restriction uses no such list and hence remains
available against every later column.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.LengthRules
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H : Ultrafilter X}

theorem contra {p q : Prop} (f : p → q) : ¬q → p → False :=
  fun n t ↦ n (f t)

theorem fromPositive {U V : Ultrafilter X} {a x y : ℕ} (T : Ultrafilter X)
    (n : code.cyc a x y = false) (e : first M U V = a) :
    first M V T = x → first M U T = y → False :=
  Rules.left n ((orderedJoint e).after T)

theorem fromNegative {U V : Ultrafilter X} {a b x y : ℕ} (T : Ultrafilter X)
    (n : code.cyc a x y = false) (w : first M U V = b ∨ first M U V = a)
    (e : first M U V ≠ b) :
    first M V T = x → first M U T = y → False :=
  Rules.left n ((orderedJoint (w.resolve_left e)).after T)

structure Parallel (M : code.Rep X) (H U V : Ultrafilter X) (b d : ℕ)
    (F : List (Ultrafilter X)) : Prop where
  firstRed : ∀ T ∈ F, code.cyc (3 - d) (first M U T) (first M H T) = true
  firstBlue : ∀ T ∈ F, code.cyc (7 - b) (first M U T) (first M H T) = true
  lastRed : ∀ T ∈ F, code.cyc d (first M V T) (first M H T) = true
  lastBlue : ∀ T ∈ F, code.cyc b (first M V T) (first M H T) = true
  chord : first M U V = b ∨ first M U V = 3 - d

theorem parallel (M : code.Rep X) (k : Blue b) (r : Red d) (f : Escapes H)
    (F : List (Ultrafilter X)) : ∃ u v : X, Parallel M H (pure u) (pure v) b d F := by
  have g := genericRow M H F
  obtain ⟨x,xrow⟩ := g.exists
  obtain ⟨y,yrow,ne⟩ := (g.and (f x)).exists
  obtain ⟨u,v,ux,xv,uy,yv,c⟩ := parallelPaths M r k ne
  refine ⟨u,v,?_,?_,?_,?_,?_⟩
  · intro T h
    rw [← xrow T h]
    exact (orderedJoint ((firstPurePure M x u).trans (rev r ux))).after T
  · intro T h
    rw [← yrow T h]
    exact (orderedJoint ((firstPurePure M y u).trans (flip M k uy))).after T
  · intro T h
    rw [← xrow T h]
    exact (orderedJoint ((firstPurePure M x v).trans xv)).after T
  · intro T h
    rw [← yrow T h]
    exact (orderedJoint ((firstPurePure M y v).trans yv)).after T
  rw [firstPurePure]
  exact c.imp_right (rev r)

end RACatalog.S0N2.RA79.PairSamples.LengthRules
