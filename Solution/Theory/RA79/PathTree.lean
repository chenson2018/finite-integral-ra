/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathOrientationEnd
public import Solution.Theory.RA79.CrossMatching
public import Mathlib.Basic.Finite.Sum

/-!
# Leaves and branching vertices in the reduced graph

Each vertex has a neighbour and at most one leaf neighbour. Leaves
cannot be three edges apart. When there is no induced six-cycle,
any three distinct neighbours of a vertex include a leaf.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

abbrev Node (M : code.Rep X) (b : ℕ) := Vertex M b ⊕ Vertex M (7 - b)

def IsLeaf (x : Node M b) := ∀ y z, (graph M b).Adj x y → (graph M b).Adj x z → y = z

def Tip (x y : Node M b) := (graph M b).Adj x y ∧ IsLeaf x ∧
  ∀ u v, (graph M b).Adj y u → (graph M b).Adj y v → u ≠ x → v ≠ x → u = v

variable {i j m : Vertex M b} {l r : Vertex M (7 - b)} {x y z t : Node M b}

theorem node_finite [Nonempty X] (M : code.Rep X) (k : Blue b) : Finite (Node M b) := by
  have : Finite (Vertex M b) := finite k (jointSeparation M k)
  have : Finite (Vertex M (7 - b)) := finite (br k) (jointSeparation M (br k))
  infer_instance

theorem node_has_neighbour (k : Blue b) (x : Node M b) : ∃ y, (graph M b).Adj x y := by
  cases x with
  | inl i =>
    obtain ⟨j,e⟩ := has_neighbour k i
    exact ⟨.inr j,e⟩
  | inr j =>
    obtain ⟨i,e⟩ := has_neighbour (br k) j
    rcases k with rfl|rfl <;> exact ⟨.inl i,e.flip⟩

theorem leafLeft : IsLeaf (M := M) (b := b) (.inl i) ↔
    ∀ u v : Vertex M (7 - b), adj i u → adj i v → u = v := by
  constructor
  · exact fun a u v e f ↦ Sum.inr.inj (a (.inr u) (.inr v) e f)
  intro a u v e f
  cases u <;> cases v <;>
    first | exact False.elim e | exact False.elim f | exact congrArg Sum.inr (a _ _ e f)

theorem leafRight : IsLeaf (M := M) (b := b) (.inr l) ↔
    ∀ u v : Vertex M b, adj u l → adj v l → u = v := by
  constructor
  · exact fun a u v e f ↦ Sum.inl.inj (a (.inl u) (.inl v) e f)
  intro a u v e f
  cases u <;> cases v <;>
    first | exact False.elim e | exact False.elim f | exact congrArg Sum.inl (a _ _ e f)

theorem tipLeft (a : Tip (M := M) (b := b) (.inl i) (.inr l)) : Terminal i l :=
  ⟨a.1,fun _ e ↦ leafLeft.mp a.2.1 _ _ e a.1,fun p q ep eq np nq ↦
    Sum.inl.inj (a.2.2 (.inl p) (.inl q) ep eq (fun h ↦ np (Sum.inl.inj h))
      (fun h ↦ nq (Sum.inl.inj h)))⟩

theorem tipRight (a : Tip (M := M) (b := b) (.inr l) (.inl i)) : Terminal l i :=
  ⟨adj.flip a.1,fun _ e ↦ leafRight.mp a.2.1 _ _ e.flip a.1,fun p q ep eq np nq ↦
    Sum.inr.inj (a.2.2 (.inr p) (.inr q) ep.flip eq.flip (fun h ↦ np (Sum.inr.inj h))
      (fun h ↦ nq (Sum.inr.inj h)))⟩

theorem leaf_unique (k : Blue b) (a : (graph M b).Adj x y) (c : (graph M b).Adj x z)
    (u : IsLeaf y) (v : IsLeaf z) : y = z := by
  cases x <;> cases y <;> cases z <;> try first | exact False.elim a | exact False.elim c
  · apply congrArg Sum.inr
    have e := leafRight.mp u
    have f := leafRight.mp v
    have t := k
    rcases t with rfl|rfl <;> apply reduced (br k) <;> intro p <;>
      exact ⟨fun t ↦ adj.flip ((e _ _ a t.flip) ▸ c),fun t ↦ adj.flip ((f _ _ c t.flip) ▸ a)⟩
  apply congrArg Sum.inl
  exact reduced k fun p ↦ ⟨fun t ↦ (leafLeft.mp u _ p a t) ▸ c,fun t ↦ (leafLeft.mp v _ p c t) ▸ a⟩

private theorem endpoint (k : Blue b) (il : adj i l) (jl : adj j l) (jr : adj j r)
    (lr : l ≠ r) (a : IsLeaf (M := M) (b := b) (.inl i))
    (c : IsLeaf (M := M) (b := b) (.inr r)) : False := by
  obtain ⟨H,h⟩ := inhabited i
  obtain ⟨K,p⟩ := inhabited j
  obtain ⟨L,y⟩ := inhabited l
  obtain ⟨Q,z⟩ := inhabited r
  have : Nonempty X := ⟨(read M H H).exists.choose⟩
  have s : i.val ⊆ j.val := subset_of_adj k fun t e ↦ (leafLeft.mp a l t il e) ▸ jl
  have t : r.val ⊆ l.val := by
    have eq := leafRight.mp c
    have u := k
    rcases u with rfl|rfl <;> apply subset_of_adj (br k) <;>
      exact fun t e ↦ adj.flip ((eq j t jr e.flip) ▸ jl)
  rw [← h.2,← p.2] at s
  rw [← z.2,← y.2] at t
  apply no_leaf_three k (jointSeparation M k) h.1 p.1
    ⟨y.1,(adj_iff k h y).mp il⟩ ⟨z.1,(adj_iff k p z).mp jr⟩ _ s t
  · intro D d V v
    have eq := leafRight.mp c
    rcases k with rfl|rfl <;> exact congrArg Subtype.val
      (eq (vertex d.1) (vertex v.1) ⟨D,mem_vertex d.1,Q,z,d.2.symm⟩
        ⟨V,mem_vertex v.1,Q,z,v.2.symm⟩)
  intro m
  exact lr (leafLeft.mp a l r il ((adj_iff k h z).mpr m.2))

theorem leaf_three (k : Blue b) (a : (graph M b).Adj x y) (c : (graph M b).Adj y z)
    (d : (graph M b).Adj z t) (u : IsLeaf x) (v : IsLeaf t) (xz : x ≠ z) (yt : y ≠ t) : False := by
  cases x <;> cases y <;> cases z <;> cases t <;>
    try first | exact False.elim a | exact False.elim c | exact False.elim d
  · exact endpoint k a c d (fun e ↦ yt (congrArg Sum.inr e)) u v
  exact endpoint k d c a (fun e ↦ xz (congrArg Sum.inr e.symm)) v u

private theorem comparable (k : Blue b) (no : ¬ HasSix M b) (a : adj i l)
    (c : adj j l) (ne : i ≠ j) (sub : i.val ⊆ j.val) :
    ∀ u v : Vertex M (7 - b), adj i u → adj i v → u = v := by
  have only (w : Vertex M (7 - b)) (f : adj i w) : w = l :=
    by_contra fun n ↦ no_square k no f a (f.mono k sub) c ne n
  exact fun u v e f ↦ (only u e).trans (only v f).symm

private theorem pick (k : Blue b) (no : ¬ HasSix M b)
    (a : adj i l) (c : adj j l) (d : adj m l) (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m) :
    (∀ u v : Vertex M (7 - b), adj i u → adj i v → u = v) ∨
    (∀ u v : Vertex M (7 - b), adj j u → adj j v → u = v) ∨
    (∀ u v : Vertex M (7 - b), adj m u → adj m v → u = v) := by
  rcases vertex_width k no a c d with (h|h)|(h|h)|(h|h)
  · exact .inl (comparable k no a c ij h)
  · exact .inr (.inl (comparable k no c a ij.symm h))
  · exact .inl (comparable k no a d im h)
  · exact .inr (.inr (comparable k no d a im.symm h))
  · exact .inr (.inl (comparable k no c d jm h))
  exact .inr (.inr (comparable k no d c jm.symm h))

theorem branch_leaf (k : Blue b) (no : ¬ HasSix M b)
    (a : (graph M b).Adj x y) (c : (graph M b).Adj x z) (d : (graph M b).Adj x t)
    (yz : y ≠ z) (yt : y ≠ t) (zt : z ≠ t) : IsLeaf y ∨ IsLeaf z ∨ IsLeaf t := by
  cases x <;> cases y <;> cases z <;> cases t <;>
    try first | exact False.elim a | exact False.elim c | exact False.elim d
  · rw [leafRight,leafRight,leafRight]
    have u := k
    rcases u with rfl|rfl <;>
      have v := pick (br k) (fun s ↦ no (s.swap k)) (adj.flip a) (adj.flip c) (adj.flip d)
        (fun e ↦ yz (congrArg Sum.inr e)) (fun e ↦ yt (congrArg Sum.inr e))
        (fun e ↦ zt (congrArg Sum.inr e))
    all_goals
      rcases v with v|v|v
      · exact .inl fun _ _ f g ↦ v _ _ f.flip g.flip
      · exact .inr (.inl fun _ _ f g ↦ v _ _ f.flip g.flip)
      exact .inr (.inr fun _ _ f g ↦ v _ _ f.flip g.flip)
  rw [leafLeft,leafLeft,leafLeft]
  exact pick k no a c d (fun e ↦ yz (congrArg Sum.inl e)) (fun e ↦ yt (congrArg Sum.inl e))
    (fun e ↦ zt (congrArg Sum.inl e))

theorem branch_unique (k : Blue b) (no : ¬ HasSix M b)
    (a : (graph M b).Adj x y) (c : (graph M b).Adj x z) (d : (graph M b).Adj x t)
    (yz : y ≠ z) (yt : y ≠ t) (zt : z ≠ t) :
    ∃! w, (graph M b).Adj x w ∧ IsLeaf w := by
  have e : ∃ w, (graph M b).Adj x w ∧ IsLeaf w := by
    rcases branch_leaf k no a c d yz yt zt with v|v|v
    · exact ⟨_,a,v⟩
    · exact ⟨_,c,v⟩
    exact ⟨_,d,v⟩
  obtain ⟨w,p,q⟩ := e
  exact ⟨w,⟨p,q⟩,fun _ h ↦ leaf_unique k h.1 p h.2 q⟩

theorem leaf_iff_degree (k : Blue b) (x : Node M b) [Fintype ((graph M b).neighborSet x)] :
    IsLeaf x ↔ (graph M b).degree x = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  constructor
  · obtain ⟨y,e⟩ := node_has_neighbour k x
    exact fun h ↦ ⟨y,e,fun z f ↦ h z y f e⟩
  rintro ⟨w,_,h⟩ y z e f
  exact (h y e).trans (h z f).symm

theorem degree_three (k : Blue b) (no : ¬ HasSix M b)
    (x : Node M b) [Fintype ((graph M b).neighborSet x)] (e : (graph M b).degree x = 3) :
    ∃! y, (graph M b).Adj x y ∧ IsLeaf y := by
  have h : 2 < ((graph M b).neighborFinset x).card := by simpa only
    [SimpleGraph.card_neighborFinset_eq_degree,e] using (by decide : 2 < 3)
  obtain ⟨u,a,v,c,w,d,uv,uw,vw⟩ := Finset.two_lt_card.mp h
  simp only [SimpleGraph.mem_neighborFinset] at a c d
  exact branch_unique k no a c d uv uw vw

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
