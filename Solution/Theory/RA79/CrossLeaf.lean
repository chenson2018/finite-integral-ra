/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossMarks
public import Solution.Theory.RA79.CrossGraph

/-!
# The sign at a neighbour of a leaf

If H is a leaf, K shares its neighbours and has an additional neighbour
Q, then every joint comparison from K to H's neighbours has one sign,
opposite to the sign of every joint comparison from K to Q.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H K L P Q D S : Ultrafilter X}

def Leaf (M : code.Rep X) (b : ℕ) (H : Ultrafilter X) :=
  ∀ D ∈ neighbours M b H, ∀ L ∈ neighbours M b H,
    neighbours M (7 - b) D = neighbours M (7 - b) L

variable [Nonempty X] (k : Blue b) (sep : JointSeparation M b)
include k sep

theorem leaf_mark (h : AtEnd M b H) (p : AtEnd M b K)
    (sub : neighbours M b H ⊆ neighbours M b K)
    (q : AtEnd M (7 - b) Q) (n : ¬ JointRed M H Q)
    (s : Escapes S) (a : first M K S = b) (c : first M Q S = 7 - b) :
    ∃ D ∈ neighbours M b H, first M D S = b := by
  apply at_mark k p a
  rcases mark_cases M H k s with r|u|v
  · exact r
  · have r := opposite_marks (br k) q (P := H) (by rwa [bd k]) c
    exact (n ⟨_,r,separate M H Q⟩).elim
  have r := opposite_marks k p v a
  exact (jointRed_iff.mp (show JointRed M H K from ⟨_,r,separate M H K⟩)
    (comparable_neighbours k sep h p sub)).elim

theorem signs_at_target (p : AtEnd M b K)
    (t : D ∈ neighbours M b K) (g : Q ∈ neighbours M b K) (r : Red (first M D Q)) :
    (∀ d, Joint M K D d → d = first M D Q) ∧
    (∀ d, Joint M K Q d → d = 3 - first M D Q) := by
  have u := g.2.ordered k sep p g.1
  have f (d) (j : Joint M K D d) := (red_cycle (t.2.all k sep p t.1 j) r u (j.after Q)).1
  refine ⟨f,fun d j ↦ ?_⟩
  have z := f _ (separate M D K).reverse
  have a : Red (first M D K) :=
    t.2.symm.ordered (br k) (sep.flip k) t.1 (by rwa [bd k])
  rw [show code.conv (first M D K) = 3 - first M D K by rcases a with e|e <;> rw [e] <;> rfl] at z
  rw [← z,rd a]
  exact (red_cycle a (g.2.all k sep p g.1 j) r (j.before D)).1.symm

theorem leaf_signs (h : AtEnd M b H) (p : AtEnd M b K) (leaf : Leaf M b H)
    (sub : neighbours M b H ⊆ neighbours M b K)
    (g : Q ∈ neighbours M b K) (n : Q ∉ neighbours M b H) :
    ∃ D ∈ neighbours M b H, Red (first M D Q) ∧
      (∀ d, Joint M K Q d → d = 3 - first M D Q) ∧
      ∀ L ∈ neighbours M b H, ∀ d, Joint M K L d → d = first M D Q := by
  obtain ⟨S,s,a,c⟩ := sep K Q p g.1 g.2
  obtain ⟨D,t,m⟩ := leaf_mark k sep h p sub g.1 (fun e ↦ n ⟨g.1,e⟩) s a c
  have r := opposite_marks (br k) g.1 (P := D) (by rwa [bd k]) c
  obtain ⟨kd,kq⟩ := signs_at_target k sep p (sub t) g r
  refine ⟨D,t,r,kq,?_⟩
  intro L l d j
  have u := leaf D t L l
  have f := (sub l).2.all k sep p l.1 j
  rcases mark_cases M L k s with e|e|e
  · obtain ⟨Y,z,w⟩ := at_mark (br k) g.1 c e
    have y := z.1
    rw [bd k] at y
    have yk := opposite_marks k p w a
    have yz : Y ∈ neighbours M (7 - b) D := u.symm ▸ z
    have yd := yz.2.symm.ordered k sep y t.1
    have yl := z.2.symm.ordered k sep y l.1
    have o := (red_cycle yk ((sub t).2.ordered k sep p t.1) yd ((separate M K D).before Y)).1
    exact ((red_cycle yk f yl (j.before Y)).1.symm.trans o).trans (kd _ (separate M K D))
  · have v := opposite_marks (br k) g.1 (P := L) (by rwa [bd k]) c
    have i := red_cycle f v (g.2.ordered k sep p g.1) (j.after Q)
    have e' := kq _ (separate M K Q)
    rw [i.2] at e'
    unfold Red at f r
    omega
  have dl := opposite_marks (br k) l.1 (P := D) (by rwa [bd k]) e
  exact (jointRed_iff.mp (show JointRed M D L from ⟨_,dl,separate M D L⟩)
    (comparable_neighbours (br k) (sep.flip k) t.1 l.1 u.subset)).elim

/-- The same sign works uniformly as both endpoints vary. -/
theorem leaf_class_signs (h : AtEnd M b H) (p : AtEnd M b K) (leaf : Leaf M b H)
    (sub : neighbours M b H ⊂ neighbours M b K) :
    ∃ d, Red d ∧ ∀ P, AtEnd M b P → neighbours M b P = neighbours M b K →
      ∀ L ∈ neighbours M b K, ∀ e, Joint M P L e →
        (L ∈ neighbours M b H → e = d) ∧ (L ∉ neighbours M b H → e = 3 - d) := by
  obtain ⟨Q,g,n⟩ := Set.exists_of_ssubset sub
  obtain ⟨D,t,r,_,_⟩ := leaf_signs k sep h p leaf sub.1 g n
  refine ⟨_,r,?_⟩
  intro P a z
  have s : neighbours M b H ⊆ neighbours M b P := by rw [z]; exact sub.1
  have v : Q ∈ neighbours M b P := by rwa [z]
  have w := (signs_at_target k sep a (s t) v r).1 _ (separate M P D)
  obtain ⟨_,_,_,_,f⟩ := leaf_signs k sep h a leaf s v n
  intro L l e j
  constructor
  · exact fun m ↦ (f L m e j).trans ((f D t _ (separate M P D)).symm.trans w)
  intro m
  have i : L ∈ neighbours M b P := by rwa [z]
  obtain ⟨_,_,_,u,o⟩ := leaf_signs k sep h a leaf s i m
  exact (u e j).trans (congrArg (3 - ·) ((o D t _ (separate M P D)).symm.trans w))

/-- The first consequence for the shape of the reduced graph.
There cannot be a three-edge path with leaves at both ends. -/
theorem no_leaf_three (h : AtEnd M b H) (p : AtEnd M b K)
    (l : L ∈ neighbours M b H) (g : Q ∈ neighbours M b K)
    (n : Q ∉ neighbours M b H) (s : neighbours M b H ⊆ neighbours M b K)
    (u : neighbours M (7 - b) Q ⊆ neighbours M (7 - b) L)
    (leaf : Leaf M (7 - b) Q) : False := by
  obtain ⟨S,f,a,c⟩ := sep H L h l.1 l.2
  rcases mark_cases M Q k f with r|e|e
  · obtain ⟨Y,y,z⟩ := at_mark (br k) l.1 c r
    have o := opposite_marks k h z a
    have v : K ∈ neighbours M (7 - b) Q := ⟨by rwa [bd k],g.2.symm⟩
    have t := leaf K v Y y
    rw [bd k] at t
    have b' := y.1
    rw [bd k] at b'
    have d := comparable_neighbours k sep h b' (s.trans t.subset)
    exact jointRed_iff.mp (show JointRed M Y H from ⟨_,o,separate M Y H⟩).symm d
  · have r := opposite_marks (br k) l.1 (P := Q) (by rwa [bd k]) c
    have d := comparable_neighbours (br k) (sep.flip k) g.1 l.1 u
    exact jointRed_iff.mp (show JointRed M Q L from ⟨_,r,separate M Q L⟩) d
  have o := opposite_marks k h e a
  exact n ⟨g.1,(show JointRed M Q H from ⟨_,o,separate M Q H⟩).symm⟩

end RACatalog.S0N2.RA79.PairSamples
