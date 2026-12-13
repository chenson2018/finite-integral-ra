/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathSides
public import Solution.Theory.RA79.LateWindow

/-!
# Profiles on the classes of the reduced graph

At an ordinary point the profile lists all labels attained at each
class. A probe has the profile of its generic points. Attainment in
that profile allows the target probe to vary with the sampled point.
Its marginal stays in the required class.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b c d e : ℕ} {x y z : Node M b}
  {P Q H L : Ultrafilter X} {u v : X}

def Occurs (P : Ultrafilter X) (x : Node M b) (d : ℕ) :=
  ∀ᶠ u in P, ∃ H, represents x H ∧ first M (pure u) H = d

theorem Occurs.pure_iff : Occurs (pure u) x d ↔
    ∃ H, represents x H ∧ first M (pure u) H = d := Iff.rfl

theorem Occurs.of_first (h : represents x H) (t : first M P H = d) : Occurs P x d :=
  (read M P H).mono fun _ e ↦ ⟨H,h,(firstPureOfEventually e).trans t⟩

theorem Occurs.nonempty (P : Ultrafilter X) (x : Node M b) : ∃ d, Occurs P x d := by
  obtain ⟨_,t⟩ := represents.exists x
  exact ⟨_,.of_first t rfl⟩

theorem Occurs.range (o : Occurs P x d) : Red d ∨ d = side x := by
  obtain ⟨u,H,h,rfl⟩ := o.exists
  exact h.atEnd.colour (pure u)

theorem Occurs.bound (o : Occurs P x d) : d < 5 := by
  obtain ⟨u,H,_,rfl⟩ := o.exists
  exact (choice M (pure u) H).choose.isLt

theorem generic_profile (k : Blue b) (P : Ultrafilter X) :
    ∀ᶠ u in P, ∀ x : Node M b, ∀ d, Occurs (pure u) x d ↔ Occurs P x d := by
  have : Nonempty X := ⟨(read M P P).exists.choose⟩
  have := node_finite M k
  suffices q : ∀ᶠ u in P, ∀ x : Node M b, ∀ d : Fin 5,
      Occurs (pure u) x d.val ↔ Occurs P x d.val from
    q.mono fun _ h x d ↦ ⟨fun t ↦ (h x ⟨d,t.bound⟩).mp t,fun t ↦ (h x ⟨d,t.bound⟩).mpr t⟩
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro d
  by_cases u : Occurs P x d.val
  · exact u.mono fun _ w ↦ iff_of_true w u
  exact (Ultrafilter.eventually_not.mpr u).mono fun _ w ↦ iff_of_false w u

theorem represents.of_neighbours (a : represents x H) (t : AtEnd M (side x) P)
    (e : neighbours M (side x) P = neighbours M (side x) H) : represents x P := by
  cases x <;> exact ⟨t,e.trans a.2⟩

theorem represents.bind (k : Blue b) {V : X → Ultrafilter X}
    (t : ∀ᶠ u in P, represents x (V u)) : represents x (P.bind V) := by
  have : Nonempty X := ⟨(read M P P).exists.choose⟩
  obtain ⟨H,h⟩ := represents.exists x
  have endp : AtEnd M (side x) (P.bind V) := fun F ↦ t.mono fun _ g ↦ g.atEnd F
  have l := side_blue k x
  have gen := generic_neighbours l (jointSeparation M l) endp
  have row : ∀ᶠ u in P.bind V, hitsAcross M (side x) u = neighbours M (side x) H :=
    t.mono fun _ g ↦ (generic_neighbours l (jointSeparation M l) g.atEnd).mono
      fun _ e ↦ e.trans (g.same h)
  obtain ⟨_,s,w⟩ := (gen.and row).exists
  exact h.of_neighbours endp (s.symm.trans w)

theorem Occurs.joint (o : Occurs P x d) (k : Blue b) :
    ∃ H, represents x H ∧ Joint M P H d := by
  classical
  have pick (u : X) : ∃ V : Ultrafilter X, Occurs (pure u) x d →
      represents x V ∧ first M (pure u) V = d := by
    by_cases h : Occurs (pure u) x d
    · obtain ⟨H,a,c⟩ := pure_iff.mp h
      exact ⟨H,fun _ ↦ ⟨a,c⟩⟩
    exact ⟨P,fun r ↦ (h r).elim⟩
  choose V v using pick
  have chosen := o.mono fun u t ↦ v u t
  let R := P.bind fun u ↦ (V u).map fun s ↦ (u,s)
  refine ⟨_,represents.bind k (V := V) (chosen.mono fun _ h ↦ h.1),R,?_,rfl,?_⟩
  · apply Ultrafilter.ext
    intro s
    change (∀ᶠ u in P, ∀ᶠ _ : X in V u, u ∈ s) ↔ ∀ᶠ u in P, u ∈ s
    simp
  change ∀ᶠ u in P, ∀ᶠ t in V u, M.L u t = d
  exact chosen.mono fun u h ↦ by rw [← h.2]; exact read M (pure u) (V u)

theorem Occurs.fixed (o : Occurs P y d) (k : Blue b) (p : represents x P)
    (f : Fixed x y e) : d = e := by
  obtain ⟨H,h,j⟩ := o.joint k
  exact f P H p h _ j

theorem Occurs.opposite (k : Blue b) (p : represents x P) (ne : side x ≠ side y) :
    Occurs P y (side y) ↔ ¬ (graph M b).Adj x y := by
  have : Nonempty X := ⟨(read M P P).exists.choose⟩
  constructor
  · intro o t
    obtain ⟨H,h,j⟩ := o.joint k
    have s := side_blue k x
    have g := p.neighbour h k t
    exact rb (g.2.all s (jointSeparation M s) p.atEnd g.1 j) (side_blue k y) rfl
  intro t
  obtain ⟨H,h⟩ := represents.exists y
  exact .of_first h (PathTests.missing h.atEnd fun j ↦ t ((p.adjacency h k ne).mpr j))

theorem Occurs.compare (h : Occurs (pure u) x d) (v : X) :
    ∃ e, Occurs (pure v) x e ∧ code.cyc (M.L u v) e d = true := by
  obtain ⟨P,p,rfl⟩ := pure_iff.mp h
  refine ⟨_,.of_first p rfl,?_⟩
  rw [← firstPurePure]
  exact triangle M (pure u) (pure v) P

theorem Occurs.target (h : Occurs (pure u) x d) (k : Blue b) :
    ∃ P v, represents x P ∧ M.L u v = d ∧
      ∀ y : Node M b, ∀ e, Occurs (pure v) y e ↔ Occurs P y e := by
  obtain ⟨P,p,rfl⟩ := pure_iff.mp h
  obtain ⟨v,g,t⟩ := ((generic_profile (M := M) k P).and
    (show ∀ᶠ v in P, M.L u v = first M (pure u) P from read M (pure u) P)).exists
  exact ⟨P,v,p,t,g⟩

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
