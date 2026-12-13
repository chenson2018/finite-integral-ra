/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossLeaf

/-!
# Propagating the blue marks at a leaf

The separator may be taken either at a leaf or, when its neighbour
has degree two, at the next edge. In the second case both possible
classes on the high side have neighbourhood contained in that of K.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H K L P Q D S : Ultrafilter X}

theorem companion_misses (k : Blue b) (r : Red (first M P H)) :
    ∃ D ∈ neighbours M b H, Joint M H D (3 - first M P H) ∧ ¬ Red (first M P D) := by
  obtain ⟨D,_,m⟩ := mixed (M := M) H k (rr r)
  refine ⟨D,⟨m.lo,_,rr r,m.hl⟩,m.hl,fun t ↦ ?_⟩
  have u := (red_cycle r (rr r) t (m.hl.before P)).1
  unfold Red at r
  omega

variable [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
include k sep

theorem comparable_marks (p : AtEnd M b P) (h : AtEnd M b H)
    (s : neighbours M b P ⊆ neighbours M b H ∨ neighbours M b H ⊆ neighbours M b P)
    (a : first M H S = b) : first M P S ≠ 7 - b := by
  intro c
  have r := opposite_marks k h c a
  have e : JointRed M P H := ⟨_,r,separate M P H⟩
  rcases s with i|i
  · exact jointRed_iff.mp e (comparable_neighbours k sep p h i)
  exact jointRed_iff.mp e.symm (comparable_neighbours k sep h p i)

theorem leaf_separator (h : AtEnd M b H) (p : AtEnd M b K)
    (leaf : Leaf M b H) (l : L ∈ neighbours M b H)
    (sub : neighbours M b H ⊆ neighbours M b K)
    (comp : ∀ Y ∈ neighbours M (7 - b) L,
      neighbours M b Y ⊆ neighbours M b K ∨ neighbours M b K ⊆ neighbours M b Y)
    (f : Escapes S) (a : first M K S = b) (c : first M L S = 7 - b) :
    first M H S = b ∧ ∀ Q ∈ neighbours M b H, first M Q S = 7 - b := by
  have low (Q) (q : Q ∈ neighbours M b H) : first M Q S = 7 - b := by
    rcases mark_cases M Q k f with r|e|e
    · obtain ⟨Y,y,z⟩ := at_mark (br k) l.1 c r
      have v := y.1
      rw [bd k] at v
      rw [leaf Q q L l] at y
      exact (comparable_marks k sep v p (comp Y y) a z).elim
    · have n := comparable_marks (br k) (sep.flip k) q.1 l.1
        (.inl (leaf Q q L l).subset) c
      rw [bd k] at n
      exact (n e).elim
    exact e
  refine ⟨?_,low⟩
  rcases mark_cases M H k f with r|e|e
  · obtain ⟨D,t,u⟩ := at_mark k p a r
    have z := u.symm.trans (low D t)
    unfold Blue at k
    omega
  · exact e
  exact (comparable_marks k sep h p (.inl sub) a e).elim

theorem leaf_outer (h : AtEnd M b H) (leaf : Leaf M b H) (l : L ∈ neighbours M b H)
    (f : Escapes S) (a : first M H S = b) (c : first M L S = 7 - b) :
    ∀ Q ∈ neighbours M b H, first M Q S = 7 - b := by
  apply (leaf_separator k sep h h leaf l (Set.Subset.refl _) _ f a c).2
  intro Y y
  right
  intro Q q
  have u : Y ∈ neighbours M (7 - b) Q := by rwa [leaf Q q L l]
  exact ⟨q.1,u.2.symm⟩

theorem leaf_no_hits (h : AtEnd M b H) (p : AtEnd M b K)
    (leaf : Leaf M b H) (l : L ∈ neighbours M b H)
    (sub : neighbours M b H ⊂ neighbours M b K)
    (two : ∀ Y ∈ neighbours M (7 - b) L,
      neighbours M b Y = neighbours M b H ∨ neighbours M b Y = neighbours M b K)
    (r : Red (first M P H)) (t : Red (first M P L)) : False := by
  obtain ⟨S,f,a,c⟩ := sep K L p l.1 (sub.1 l).2
  have comp (Y) (y : Y ∈ neighbours M (7 - b) L) :
      neighbours M b Y ⊆ neighbours M b K ∨ neighbours M b K ⊆ neighbours M b Y := by
    rcases two Y y with i|i
    · exact .inl (i.subset.trans sub.1)
    exact .inr i.symm.subset
  obtain ⟨hs,ls⟩ := leaf_separator k sep h p leaf l sub.1 comp f a c
  rcases mark_cases M P k f with m|m|m
  · have lt := l.2.ordered k sep h l.1
    have ne := (red_cycle r lt t ((separate M H L).before P)).2
    have bnd := upperBound k l.1 (show Joint M S L b by
      have j := (separate M L S).reverse
      rwa [c,show code.conv (7 - b) = b by rcases k with rfl|rfl <;> decide] at j)
    have bnd' := upperBound (br k) (L := K) (by rwa [bd k])
      (show Joint M S K (7 - b) by
        have j := (separate M K S).reverse
        rwa [a,show code.conv b = 7 - b by rcases k with rfl|rfl <;> decide] at j)
    have n : first M P S ≠ first M P H := by
      intro e
      have := aboveFirst k bnd h m e
      unfold Blue at k
      omega
    have e : first M P S = first M P L := by unfold Red at m r; omega
    have u := aboveFirst (br k) bnd' l.1 m e
    rw [bd k] at u
    unfold Blue at k
    omega
  · obtain ⟨D,g,_,n⟩ := companion_misses k r
    exact n (opposite_marks (br k) g.1 (P := P) (by rwa [bd k]) (ls D g))
  obtain ⟨Y,y,j,n⟩ := companion_misses (br k) t
  have u := y.1
  rw [bd k] at u
  rcases two Y y with i|i
  · have z : L ∈ neighbours M b Y := by rwa [i]
    have leafY : Leaf M b Y := by unfold Leaf; rw [i]; exact leaf
    have ys := (leaf_separator k sep u p leafY z (i.subset.trans sub.1) comp f a c).1
    exact n (opposite_marks k u m ys)
  obtain ⟨d,v,sign⟩ := leaf_class_signs k sep h p leaf sub
  have w := opposite_marks k p m a
  have kl := (sub.1 l).2.ordered k sep p l.1
  have eq := (red_cycle w kl t ((separate M K L).before P)).2
  have z := (sign K p rfl L (sub.1 l) _ (separate M K L)).1 l
  have e := (sign Y u i L (sub.1 l) _ j.reverse).1 l
  rw [show code.conv (3 - first M P L) = first M P L by
    rcases t with e|e <;> rw [e] <;> rfl] at e
  have we := (red_cycle w kl t ((separate M K L).before P)).1
  unfold Red at w
  omega

/-- At a degree-two neighbour L of a leaf H, a separator on K,Q
determines the mark of L and the ordered sign from L to Q. -/
theorem leaf_next (h : AtEnd M b H) (p : AtEnd M b K)
    (leaf : Leaf M b H) (l : L ∈ neighbours M b H)
    (sub : neighbours M b H ⊆ neighbours M b K)
    (two : ∀ Y ∈ neighbours M (7 - b) L, neighbours M b Y ⊆ neighbours M b K)
    (g : Q ∈ neighbours M b K) (n : Q ∉ neighbours M b H)
    (f : Escapes S) (a : first M K S = b) (c : first M Q S = 7 - b) :
    first M L S = b ∧ Red (first M L Q) ∧ first M L Q = first M K L := by
  obtain ⟨D,t,m⟩ := leaf_mark k sep h p sub g.1 (fun e ↦ n ⟨g.1,e⟩) f a c
  have i : first M L S = b := by
    rcases mark_cases M L k f with r|e|e
    · obtain ⟨Y,y,z⟩ := at_mark (br k) g.1 c r
      have u := y.1
      rw [bd k] at u
      exact (comparable_marks k sep u p (.inl (two Y y)) a z).elim
    · exact e
    have o := opposite_marks (br k) l.1 (P := D) (by rwa [bd k]) e
    have u := comparable_neighbours (br k) (sep.flip k) t.1 l.1 (leaf D t L l).subset
    exact (jointRed_iff.mp (show JointRed M D L from ⟨_,o,separate M D L⟩) u).elim
  have r := opposite_marks (br k) g.1 (P := L) (by rwa [bd k]) c
  exact ⟨i,r,((signs_at_target k sep p (sub l) g r).1 _ (separate M K L)).symm⟩

end RACatalog.S0N2.RA79.PairSamples
