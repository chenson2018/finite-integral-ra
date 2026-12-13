/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathLiftLongest

/-!
# Uniform joint signs on internal edges of a longest path

From either leaf the next two edges after the first have a common
sign for all probes and all couplings. With five or six vertices,
the two pairs overlap, so the signs agree in path order.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b d e n : ℕ} {p : ℕ → Node M b}
  {x y z w : Node M b} {H L : Ultrafilter X}

def Fixed (x y : Node M b) (d : ℕ) :=
  ∀ H L, represents x H → represents y L → ∀ t, Joint M H L t → t = d

theorem Fixed.flip (f : Fixed x y d) (r : Red d) : Fixed y x (3 - d) := by
  intro P Q a b t j
  have eq := f Q P b a _ j.reverse
  obtain ⟨_,_,_,ev⟩ := j
  obtain ⟨u,h⟩ := ev.exists
  rw [← sound.lawful.conv_conv (show t < code.k by rw [← h]; exact M.lt _ _),eq]
  rcases r with rfl|rfl <;> rfl

theorem Fixed.unique (f : Fixed x y d) (g : Fixed x y e) : d = e := by
  obtain ⟨P,a⟩ := represents.exists x
  obtain ⟨Q,c⟩ := represents.exists y
  exact (f P Q a c _ (separate M _ _)).symm.trans (g P Q a c _ (separate M _ _))

theorem represents.same (a : represents x H) (c : represents x L) :
    neighbours M (side x) H = neighbours M (side x) L := by
  cases x <;> exact a.2.trans c.2.symm

theorem represents.neighbour (a : represents x H) (c : represents y L)
    (k : Blue b) (e : (graph M b).Adj x y) : L ∈ neighbours M (side x) H := by
  have eq := opposite k e
  have h := side_blue k x
  unfold Blue at h
  exact ⟨eq ▸ c.atEnd,(a.adjacency c k (by omega)).mp e⟩

theorem leaf_fixed (k : Blue b) (t : IsLeaf x)
    (xy : (graph M b).Adj x y) (yz : (graph M b).Adj y z)
    (zw : (graph M b).Adj z w) (miss : ¬ (graph M b).Adj x w) :
    ∃ d, Red d ∧ Fixed y z d ∧ Fixed z w d := by
  obtain ⟨A,a⟩ := represents.exists x
  obtain ⟨B,v⟩ := represents.exists y
  obtain ⟨C,c⟩ := represents.exists z
  obtain ⟨D,u⟩ := represents.exists w
  have : Nonempty X := ⟨(read M A A).exists.choose⟩
  have h := side_blue k x
  have zx : side z = side x := by rw [opposite k yz,opposite k xy,bd h]
  have ne : side x ≠ side w := by
    rw [opposite k zw,zx]
    unfold Blue at h
    omega
  have l := a.leaf k t
  have ch := c.atEnd
  rw [zx] at ch
  have ab := a.neighbour v k xy
  have sub : neighbours M (side x) A ⊂ neighbours M (side x) C := by
    refine ⟨l.subset h ab.1 ch ab.2 (v.neighbour c k yz).2,?_⟩
    intro back
    have cd := c.neighbour u k zw
    rw [zx] at cd
    exact miss ((a.adjacency u k ne).mpr (back cd).2)
  obtain ⟨d,r,sign⟩ := leaf_class_signs h (jointSeparation M h) a.atEnd ch l sub
  have atZ {P} (s : represents z P) := by
    have p := s.atEnd
    have q := s.same c
    rw [zx] at p q
    exact sign P p q
  have f : Fixed z y d := by
    intro P Q s j e coupling
    have m := a.neighbour j k xy
    exact (atZ s Q (sub.1 m) e coupling).1 m
  refine ⟨_,rr r,f.flip r,?_⟩
  intro P Q s j e coupling
  have m := c.neighbour j k zw
  rw [zx] at m
  exact (atZ s Q m e coupling).2 fun e ↦ miss ((a.adjacency j k ne).mpr e.2)

theorem Longest.startFixed (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (h : 3 ≤ n) : ∃ d, Red d ∧ Fixed (p 1) (p 2) d ∧ Fixed (p 2) (p 3) d := by
  apply leaf_fixed k (a.startLeaf k no) (a.edge 0 (by omega))
    (a.edge 1 (by omega)) (a.edge 2 (by omega))
  intro t
  have := a.adjacent k no (by omega) h t
  omega

theorem Longest.signs (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b) (h : 4 ≤ n) :
    ∃ d e, Red d ∧ Red e ∧ (n ≤ 5 → d = e) ∧
      Fixed (p 1) (p 2) d ∧ Fixed (p 2) (p 3) d ∧
      Fixed (p (n - 3)) (p (n - 2)) e ∧ Fixed (p (n - 2)) (p (n - 1)) e := by
  obtain ⟨d,r,f,g⟩ := a.startFixed k no (by omega)
  obtain ⟨z,s,t,u⟩ := a.reverse.startFixed k no (by omega)
  refine ⟨d,_,r,rr s,?_,f,g,u.flip s,t.flip s⟩
  intro small
  have cases : n = 4 ∨ n = 5 := by omega
  rcases cases with rfl|rfl
  · exact f.unique (u.flip s)
  exact g.unique (u.flip s)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
