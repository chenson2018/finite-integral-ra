/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathProfileRules
public import Solution.Theory.RA79.CheckProfiles
public import Solution.Theory.RA79.HexagonWitness

/-!
# Finite profile tests for a numbered graph

The four labels are the two red signs and the two blue directions,
in that order. A table specifies the side of each vertex, the edge
relation and any known joint signs. It need not specify every sign.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion Checks
variable {X I : Type*} {M : code.Rep X} {b c d : ℕ}

structure ProfileTable (I : Type*) where
  arm : I → Label
  edge : I → I → Prop
  sign : I → I → Label → Prop

namespace ProfileTable
variable {T : ProfileTable I} {V : I → Node M b} {P : Ultrafilter X}

def red (a : Label) := a = 0 ∨ a = 1

def similar (T : ProfileTable I) (i j : I) :=
  (∀ t, T.edge i t → T.edge j t) ∨ (∀ t, T.edge j t → T.edge i t)

structure Allowed (T : ProfileTable I) (p : Profile I) : Prop where
  present : ∀ i, ∃ a, a ∈ p i
  range : ∀ i a, a ∈ p i → red a ∨ a = T.arm i
  cover : ∀ a, red a → ∀ t : Label, (t = 2 ∨ t = 3) → ∃ i, T.arm i = t ∧ a ∈ p i
  pair : ∀ i j, T.edge i j → ∀ a f, red a → red f → a ∈ p i → f ∈ p j →
    f = rev a ∧ ∀ z, T.sign i j z → a = z
  blocked : ∀ i j, T.edge i j → T.arm i ∈ p i → T.arm j ∈ p j →
    ∃ a, red a ∧ ∀ t, similar T i t ∨ similar T j t → a ∉ p t

structure Generic (T : ProfileTable I) (i : I) (p : Profile I) : Prop where
  comparable : ∀ j, T.similar i j → T.arm j ∈ p j
  blue : ∀ j, T.arm i ≠ T.arm j → (T.arm j ∈ p j ↔ ¬ T.edge i j)
  missing : ∀ j, T.similar i j ∨ (T.arm i ≠ T.arm j ∧ ¬ T.edge i j) →
    ∀ a, red a → a ∉ p j
  fixed : ∀ j z, T.sign i j z → ∀ a ∈ p j, a = z

structure Realized (T : ProfileTable I) (live : Set (Profile I)) (link : Links I) : Prop where
  allowed : ∀ p ∈ live, Allowed T p
  generic : ∀ i, ∃ p ∈ live, Generic T i p
  ends : ∀ p a q, link p a q → p ∈ live ∧ q ∈ live
  reverse : ∀ p a q, link p a q → link q (rev a) p
  matching : ∀ p a q, link p a q → matched p a q
  demands : ∀ p a q, link p a q → ∀ u v, legal a v u = true →
    ∃ r, link p u r ∧ link q v r
  targets : ∀ p ∈ live, ∀ i, ∀ a ∈ p i, ∃ q, Generic T i q ∧ link p a q

abbrev label := Hexagon.Frame.label

structure Numbering (T : ProfileTable I) (V : I → Node M b) (c d : ℕ) : Prop where
  base : Blue b
  blue : Blue c
  positive : Red d
  full : Function.Surjective V
  sides : ∀ i, side (V i) = label c d (T.arm i)
  edges : ∀ i j, (graph M b).Adj (V i) (V j) ↔ T.edge i j
  signs : ∀ i j z, T.sign i j z → Fixed (V i) (V j) (label c d z)

namespace Numbering
variable (a : Numbering T V c d)
include a

theorem inject : Function.Injective (label c d) := by
  have all (k : Blue c) (r : Red d) :
      ∀ u v, label c d u = label c d v → u = v := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide +kernel
  exact fun _ _ ↦ all a.blue a.positive _ _

theorem red_iff (z : Label) : Red (label c d z) ↔ red z := by
  have all (k : Blue c) (r : Red d) :
      ∀ u, Red (label c d u) ↔ red u := by
    unfold Red red
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide +kernel
  exact all a.blue a.positive z

theorem reverse_label (z : Label) : code.conv (label c d z) = label c d (rev z) := by
  have all (k : Blue c) (r : Red d) :
      ∀ u, code.conv (label c d u) = label c d (rev u) := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide +kernel
  exact all a.blue a.positive z

theorem labelAt {i : I} {e : ℕ} (h : Occurs P (V i) e) : ∃ z, e = label c d z :=
  Hexagon.Frame.label_range a.blue a.positive _ (h.range.imp_right fun (t : e = side (V i)) ↦
    t.symm ▸ side_blue a.base (V i))

theorem similar_to {i j : I} (h : T.similar i j) : Comparable (V i) (V j) := by
  have sub {u v} (f : ∀ t, T.edge u t → T.edge v t) : Subrow (V u) (V v) := by
    intro x
    obtain ⟨t,rfl⟩ := a.full x
    exact fun e ↦ (a.edges _ _).mpr (f t ((a.edges _ _).mp e))
  exact h.imp sub sub

omit a in
def row (V : I → Node M b) (c d : ℕ) (P : Ultrafilter X) : Profile I :=
  fun i ↦ {u | Occurs P (V i) (label c d u)}

theorem allowed (P : Ultrafilter X) : Allowed T (row V c d P) := by
  constructor
  · intro i
    obtain ⟨_,t⟩ := Occurs.nonempty P (V i)
    obtain ⟨u,rfl⟩ := a.labelAt t
    exact ⟨u,t⟩
  · intro i u h
    change Occurs P (V i) _ at h
    exact h.range.imp (a.red_iff _).mp (fun t ↦ a.inject (t.trans (a.sides i)))
  · intro u r t g
    have k : Blue (label c d t) := by
      rcases g with rfl|rfl
      · exact a.blue
      exact br a.blue
    obtain ⟨x,e,w⟩ := Occurs.covers a.base k ((a.red_iff u).mpr r) (M := M) P
    obtain ⟨i,rfl⟩ := a.full x
    exact ⟨i,a.inject ((a.sides i).symm.trans e),w⟩
  · intro i j f u v r s h g
    obtain ⟨e,z⟩ := Occurs.local_signs a.base ((a.edges i j).mpr f)
      ((a.red_iff u).mpr r) ((a.red_iff v).mpr s) h g
    refine ⟨a.inject ?_,fun t y ↦ a.inject (z _ (a.signs i j t y))⟩
    rw [e,← a.reverse_label]
    rcases (a.red_iff u).mpr r with h|h <;> rw [h] <;> rfl
  intro i j f h g
  change Occurs P (V i) (label c d (T.arm i)) at h
  change Occurs P (V j) (label c d (T.arm j)) at g
  rw [← a.sides] at h g
  obtain ⟨e,r,w⟩ := Occurs.blocked a.base ((a.edges i j).mpr f) h g
  obtain ⟨u,rfl⟩ := Hexagon.Frame.label_range a.blue a.positive _ (Or.inl r)
  exact ⟨u,(a.red_iff u).mp r,fun t m ↦ w (V t) (m.imp a.similar_to a.similar_to)⟩

theorem generic {i : I} (p : represents (V i) P) : Generic T i (row V c d P) := by
  constructor
  · intro j s
    change Occurs P (V j) (label c d (T.arm j))
    rw [← a.sides]
    exact (a.similar_to s).blue a.base p
  · intro j ne
    have h : side (V i) ≠ side (V j) := by
      rw [a.sides,a.sides]
      exact fun e ↦ ne (a.inject e)
    change Occurs P (V j) (label c d (T.arm j)) ↔ _
    rw [← a.sides,Occurs.opposite a.base p h,a.edges]
  · intro j miss v r h
    change Occurs P (V j) (label c d v) at h
    obtain ⟨Q,g,o⟩ := h.joint a.base
    have hit : JointRed M P Q := ⟨_,(a.red_iff _).mpr r,o⟩
    rcases miss with t|⟨ne,t⟩
    · exact (a.similar_to t).miss a.base p g hit
    have diff : side (V i) ≠ side (V j) := by
      rw [a.sides,a.sides]
      exact fun f ↦ ne (a.inject f)
    exact t ((a.edges _ _).mp ((p.adjacency g a.base diff).mpr hit))
  exact fun j z f u w ↦ a.inject (Occurs.fixed w a.base p (a.signs i j z f))

theorem realize : ∃ live link, Realized T live link := by
  let ordinary (x : X) := row V c d (pure x)
  let link : Links I := fun p u q ↦ ∃ x y, ordinary x = p ∧ ordinary y = q ∧ M.L x y = label c d u
  have gen (P : Ultrafilter X) : ∀ᶠ x in P, ordinary x = row V c d P := by
    apply (generic_profile (M := M) a.base P).mono
    intro x t
    funext i
    exact Set.ext fun u ↦ t _ _
  refine ⟨Set.range ordinary,link,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨x,rfl⟩
    exact a.allowed _
  · intro i
    obtain ⟨P,p⟩ := represents.exists (V i)
    exact ⟨_,(gen P).exists,a.generic p⟩
  · rintro _ _ _ ⟨x,y,rfl,rfl,_⟩
    exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  · rintro _ u _ ⟨x,y,rfl,rfl,h⟩
    exact ⟨y,x,rfl,rfl,by rw [M.L_conv sound.lawful x y,h,a.reverse_label]⟩
  · rintro _ u _ ⟨x,y,rfl,rfl,h⟩ i
    constructor
    · intro v t
      obtain ⟨_,m,f⟩ := Occurs.compare t y
      obtain ⟨w,rfl⟩ := a.labelAt m
      exact ⟨w,m,by rwa [h,Hexagon.Frame.label_table a.blue a.positive] at f⟩
    intro w t
    obtain ⟨P,p,s⟩ := Occurs.pure_iff.mp t
    have q := Occurs.of_first (P := pure x) p rfl
    obtain ⟨v,e⟩ := a.labelAt q
    refine ⟨v,Occurs.of_first p e,?_⟩
    have cyc := triangle M (pure x) (pure y) P
    rwa [firstPurePure,h,s,e,Hexagon.Frame.label_table a.blue a.positive] at cyc
  · rintro _ _ _ ⟨x,y,rfl,rfl,h⟩ u v ok
    obtain ⟨z,g,f⟩ := Hexagon.Frame.label_witness a.blue a.positive h u v ok
    exact ⟨ordinary z,⟨x,z,rfl,rfl,g⟩,y,z,rfl,rfl,f⟩
  rintro _ ⟨x,rfl⟩ i u h
  obtain ⟨P,y,p,w,q⟩ := Occurs.target h a.base
  refine ⟨row V c d P,a.generic p,x,y,rfl,?_,w⟩
  funext j
  exact Set.ext fun v ↦ q _ _

end Numbering
end ProfileTable
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
