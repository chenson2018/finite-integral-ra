/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedCell

/-!
# Restrictions on hits and mixed signs in a complete component

A probe hitting one side cannot hit the other. Two signs on the same
side force a blue mark, and exclude any joint red contact with a probe
having that mark. The chosen separators of distinct cells have different
blue labels if both comparisons are blue.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b c d : ℕ} {H L P Q S T U : Ultrafilter X}
  {i : Vertex M b} {j : Vertex M (7 - b)}

theorem Both.miss (u : Both P i) (hits : ∀ H ∈ probes i, Red (first M Q H)) :
    ¬ JointRed M P Q := by
  rintro ⟨d,r,w⟩
  obtain ⟨H,h,e⟩ := u d r
  have t := w.after H
  rw [e] at t
  exact Rules.neqR r (red_cycle r (hits H h) r t).2

variable [Nonempty X]

namespace Isolated

variable (a : Isolated i j) (k : Blue b)
include a k

section Separator
variable (h : H ∈ probes i) (l : L ∈ probes j) (s : Separates M H L S b)
include h l s

theorem hits_high (m : first M P S = 7 - b) (u : U ∈ probes i) :
    Red (first M P U) :=
  opposite_marks k u.1 m ((a.high_iff k h l s u.1).mp u)

theorem hits_low (m : first M P S = b) (u : U ∈ probes j) :
    Red (first M P U) :=
  opposite_marks (br k) u.1 (by rwa [bd k]) ((a.low_iff k h l s u.1).mp u)

/-- A red hit at a high probe excludes two labels at the separator. -/
theorem high_hit (u : U ∈ probes i) (r : Red (first M P U)) :
    first M P S ≠ b ∧ first M P S ≠ first M P U := by
  constructor
  · intro m
    obtain ⟨D,p,_,n⟩ := companion_misses k r
    exact n (a.hits_low k h l s m (a.low_of_joint u p.1 p.2))
  intro m
  have z := ((s.arch k).window k).mark k r u.1 m rfl
  exact Rules.neqB k (((a.high_iff k h l s u.1).mp u).symm.trans z)

theorem low_hit (u : U ∈ probes j) (r : Red (first M P U)) :
    first M P S ≠ 7 - b ∧ first M P S ≠ first M P U := by
  constructor
  · intro m
    obtain ⟨D,p,_,n⟩ := companion_misses (br k) r
    have t := p.1
    rw [bd k] at t
    exact n (a.hits_high k h l s m (a.high_of_joint u t p.2))
  intro m
  have z := (((s.arch k).window k).flip k).mark (br k) r u.1 m rfl
  rw [bd k] at z
  exact Rules.neqB k (z.symm.trans ((a.low_iff k h l s u.1).mp u))

theorem both_high (u : Both P i) : first M P S = 7 - b := by
  rcases mark_cases M P k s.free with r|m|m
  · obtain ⟨U,t,e⟩ := u _ r
    exact ((a.high_hit k h l s t (e.symm ▸ r)).2 e.symm).elim
  · obtain ⟨U,t,e⟩ := u 1 (.inl rfl)
    exact ((a.high_hit k h l s t (.inl e)).1 m).elim
  exact m

theorem both_low (u : Both P j) : first M P S = b := by
  rcases mark_cases M P k s.free with r|m|m
  · obtain ⟨U,t,e⟩ := u _ r
    exact ((a.low_hit k h l s t (e.symm ▸ r)).2 e.symm).elim
  · exact m
  obtain ⟨U,t,e⟩ := u 1 (.inl rfl)
  exact ((a.low_hit k h l s t (.inl e)).1 m).elim

theorem miss_high (u : Both P i) (v : first M Q S = first M P S) :
    ¬ JointRed M P Q :=
  u.miss fun _ g ↦ a.hits_high k h l s (v.trans (a.both_high k h l s u)) g

theorem miss_low (u : Both P j) (v : first M Q S = first M P S) :
    ¬ JointRed M P Q :=
  u.miss fun _ g ↦ a.hits_low k h l s (v.trans (a.both_low k h l s u)) g

end Separator

/-- An arbitrary probe, in particular an ordinary point, cannot hit both sides. -/
theorem no_hits (h : H ∈ probes i) (l : L ∈ probes j)
    (u : Red (first M P H)) (v : Red (first M P L)) : False := by
  obtain ⟨S,f,p,q⟩ := jointSeparation M k H L h.1 l.1 ((adj_iff k h l).mp a.1)
  have s : Separates M H L S b := ⟨h.1,l.1,f,p,q⟩
  obtain ⟨m,n⟩ := a.high_hit k h l s h u
  obtain ⟨e,g⟩ := a.low_hit k h l s l v
  have w := (mark_cases M P k f).resolve_right fun o ↦ o.elim m e
  have t := (red_cycle u (s.hits k).1 v (triangle M P H L)).2
  exact Rules.splitRed u w n (t ▸ g)

end Isolated

namespace Cell.Rep
variable {x y : Cell M b} (p : x.Rep) (q : y.Rep) (k : Blue b)
include k

theorem high_iff (u : AtEnd M b U) :
    U ∈ probes x.high ↔ first M U p.W = b :=
  x.isolated.high_iff k p.high p.low p.sep u

theorem low_iff (u : AtEnd M (7 - b) U) :
    U ∈ probes x.low ↔ first M U p.W = 7 - b :=
  x.isolated.low_iff k p.high p.low p.sep u

theorem high_unique (u : U ∈ probes x.high) :
    first M U q.W = b ↔ x = y := by
  rw [← q.high_iff k u.1]
  exact ⟨fun t ↦ Cell.high_injective (Subtype.ext (u.2.symm.trans t.2)),fun e ↦ e ▸ u⟩

theorem low_unique (u : U ∈ probes x.low) :
    first M U q.W = 7 - b ↔ x = y := by
  rw [← q.low_iff k u.1]
  exact ⟨fun t ↦ Cell.low_injective (Subtype.ext (u.2.symm.trans t.2)),fun e ↦ e ▸ u⟩

theorem foreign (n : x ≠ y) : Foreign M b (probes x.high) (probes x.low) q.W :=
  ⟨q.sep.free,fun _ u ↦ mt (q.high_unique k u).mp n,fun _ u ↦ mt (q.low_unique k u).mp n⟩

theorem avoid_red (n : x ≠ y) :
    ¬ (Red (first M p.H q.W) ∧ Red (first M p.L q.W)) :=
  p.avoid q.W (q.foreign k n)

theorem one_blue (n : x ≠ y) :
    first M p.H q.W = 7 - b ∨ first M p.L q.W = b := by
  by_contra! fail
  obtain ⟨f,g,h⟩ := q.foreign k n
  exact p.avoid_red q k n
    ⟨(mark_cases M p.H k f).resolve_right (fun e ↦ e.elim (g _ p.high) fail.1),
     (mark_cases M p.L k f).resolve_right (fun e ↦ e.elim fail.2 (h _ p.low))⟩

theorem different (n : x ≠ y) : p.W ≠ q.W := by
  intro e
  exact n ((q.high_unique k p.high).mp (e ▸ p.sep.left))

theorem no_equal_blue (n : x ≠ y) (t : Blue c)
    (u : first M p.W q.W = c) (v : first M q.W p.W = c) : False := by
  rcases p.one_blue q k n with m|m
  · have g := triangle M p.H p.W q.W
    have f := triangle M p.H q.W p.W
    rw [p.sep.left,u,m] at g
    rw [p.sep.left,v,m] at f
    rcases k with rfl|rfl <;> rcases t with rfl|rfl <;> contradiction
  have g := triangle M p.L p.W q.W
  have f := triangle M p.L q.W p.W
  rw [p.sep.right,u,m] at g
  rw [p.sep.right,v,m] at f
  rcases k with rfl|rfl <;> rcases t with rfl|rfl <;> contradiction

end Cell.Rep

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
