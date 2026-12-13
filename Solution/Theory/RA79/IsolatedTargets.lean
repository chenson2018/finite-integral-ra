/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedSupport

/-!
# Target rules across the list of complete components

A signed target at a generic point can be retained with its marks.
For a joint red comparison between opposite sides of the same complete
component, the sign rule at a foreign separator follows by taking that
separator last and excluding the own-side blue label there.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {P Q H L U S : Ultrafilter X}
  {i : Vertex M b} {j : Vertex M (7 - b)}

/-- A finite list supplying all ordinary points also supplies a generic point. -/
theorem Supports.some_index {I : Type*} [Finite I] (v : I → Vertex M b)
    (all : ∀ x : X, ∃ t, Supports M (pure x) (v t) d) (P : Ultrafilter X) :
    ∃ t, Supports M P (v t) d :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall all)

theorem Supports.target (u : Supports M P i d) (k : Blue b) (r : Red d)
    (detect : ∀ U, AtEnd M b U → (U ∈ probes i ↔ first M U S = b)) :
    ∃ U ∈ probes i, Joint M P U d ∧
      ∀ T, Window M T b → first M P T = d → first M U T = 7 - b := by
  obtain ⟨U,t,w,m,_⟩ := u.retain detect (separate M P P)
  exact ⟨U,t,w,fun T win ↦ m T k win r⟩

theorem no_shared_sign (g : Joint M P Q d) (r : Red d)
    (t : Red (first M P S)) : first M P S ≠ first M Q S := by
  intro e
  have j := g.after S
  rw [← e] at j
  obtain ⟨a,b⟩ := red_cycle r t t j
  exact Rules.neqR r (a.trans b)

variable [Nonempty X]

theorem Isolated.low_only (a : Isolated i j) (k : Blue b) (h : H ∈ probes i)
    {q : Vertex M (7 - b)} (r : Red d) : Supports M H q d ↔ q = j := by
  constructor
  · intro t
    obtain ⟨_,⟨U,u,e⟩,_,f⟩ := (t.and (a.generic_low k h)).exists
    exact Subtype.ext (u.2.symm.trans ((f U u.1).mp (e.symm ▸ r)).2)
  rintro rfl
  exact a.support_low k h r

theorem Isolated.high_only (a : Isolated i j) (k : Blue b) (l : L ∈ probes j)
    {p : Vertex M b} (r : Red d) : Supports M L p d ↔ p = i := by
  constructor
  · intro t
    obtain ⟨_,⟨U,u,e⟩,_,f⟩ := (t.and (a.generic_high k l)).exists
    exact Subtype.ext (u.2.symm.trans ((f U u.1).mp (e.symm ▸ r)).2)
  rintro rfl
  exact a.support_high k l r

namespace Cell.Rep

variable {x y : Cell M b} (q : y.Rep) (k : Blue b)
include k

theorem joint_high (h : H ∈ probes x.high) (l : L ∈ probes x.low)
    (r : Red d) (g : Joint M L H d) (m : first M L q.W = d) :
    first M H q.W = 7 - b := by
  rcases mark_cases M H k q.sep.free with p|e|e
  · have t := g.after q.W
    rw [m] at t
    exact (Rules.neqR r (red_cycle r p r t).2).elim
  · have eq := (q.low_unique k l).mpr ((q.high_unique k h).mp e)
    exact (rb r (br k) (m.symm.trans eq)).elim
  exact e

theorem joint_low (h : H ∈ probes x.high) (l : L ∈ probes x.low)
    (r : Red d) (g : Joint M H L d) (m : first M H q.W = d) :
    first M L q.W = b := by
  rcases mark_cases M L k q.sep.free with p|e|e
  · have t := g.after q.W
    rw [m] at t
    exact (Rules.neqR r (red_cycle r p r t).2).elim
  · exact e
  have eq := (q.high_unique k h).mpr ((q.low_unique k l).mp e)
  exact (rb r k (m.symm.trans eq)).elim

include q

theorem target_high (r : Red d) (u : Supports M P y.high d) :
    ∃ H ∈ probes y.high, Joint M P H d ∧
      ∀ {z : Cell M b} (p : z.Rep), first M P p.W = d → first M H p.W = 7 - b := by
  obtain ⟨H,h,g,t⟩ := u.target k r (fun _ v ↦ q.high_iff k v)
  exact ⟨H,h,g,fun p ↦ t _ ((p.sep.arch k).window k)⟩

theorem target_low (r : Red d) (u : Supports M P y.low d) :
    ∃ L ∈ probes y.low, Joint M P L d ∧
      ∀ {z : Cell M b} (p : z.Rep), first M P p.W = d → first M L p.W = b := by
  obtain ⟨L,l,g,t⟩ := u.target (br k) r (fun _ v ↦ q.low_iff k v)
  refine ⟨L,l,g,?_⟩
  intro z p e
  exact (t _ (((p.sep.arch k).window k).flip k) e).trans (bd k)

end Cell.Rep
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
