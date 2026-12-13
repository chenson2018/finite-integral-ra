/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathProfiles
public import Solution.Theory.RA79.HiddenPartnerRules

/-!
# Local profile tests

Ordinary points attain both red signs at each end. Hitting two
adjacent classes in red fixes their signs. Missing both leaves
a red sign that cannot occur at any class with a neighbourhood
comparable to one of their neighbourhoods.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b c d e : ℕ} {x y z : Node M b}
  {P Q H L W : Ultrafilter X} {u : X}

def Subrow (x y : Node M b) := ∀ z, (graph M b).Adj x z → (graph M b).Adj y z

def Comparable (x y : Node M b) := Subrow x y ∨ Subrow y x

theorem Subrow.side_eq (a : Subrow x y) (k : Blue b) : side x = side y := by
  obtain ⟨z,t⟩ := node_has_neighbour k x
  exact (bd (side_blue k x)).symm.trans (by
    rw [← opposite k t,opposite k (a z t),bd (side_blue k y)])

theorem Subrow.inclusion (a : Subrow x y) (k : Blue b)
    (h : represents x H) (l : represents y L) :
    neighbours M (side x) H ⊆ neighbours M (side y) L := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rw [show neighbours M (side (.inl i : Node M b)) H = i.val from h.2,
        show neighbours M (side (.inl j : Node M b)) L = j.val from l.2]
      exact subset_of_adj k fun q t ↦ a (.inr q) t
    | inr j =>
      have : b = 7 - b := a.side_eq k
      unfold Blue at k
      omega
  | inr i =>
    cases y with
    | inl j =>
      have : 7 - b = b := a.side_eq k
      unfold Blue at k
      omega
    | inr j =>
      rw [show neighbours M (side (.inr i : Node M b)) H = i.val from h.2,
        show neighbours M (side (.inr j : Node M b)) L = j.val from l.2]
      rcases k with rfl|rfl <;> exact subset_of_adj (br (by unfold Blue; decide))
        fun q t ↦ adj.flip (a (.inl q) t.flip)

theorem Subrow.miss (a : Subrow x y) (k : Blue b)
    (h : represents x H) (l : represents y L) : ¬ JointRed M H L := by
  have : Nonempty X := ⟨(read M H H).exists.choose⟩
  have s := a.inclusion k h l
  have e := l.atEnd
  rw [← a.side_eq k] at s e
  have g := side_blue k x
  exact fun t ↦ jointRed_iff.mp t (comparable_neighbours g (jointSeparation M g) h.atEnd e s)

theorem Comparable.same (a : Comparable x y) (k : Blue b) : side x = side y :=
  a.elim (fun e ↦ e.side_eq k) (fun e ↦ (e.side_eq k).symm)

theorem Comparable.miss (a : Comparable x y) (k : Blue b)
    (h : represents x H) (l : represents y L) : ¬ JointRed M H L :=
  a.elim (fun e ↦ e.miss k h l) (fun e t ↦ e.miss k l h t.symm)

theorem Comparable.blue (a : Comparable x y) (k : Blue b)
    (h : represents x H) : Occurs H y (side y) := by
  obtain ⟨L,l⟩ := represents.exists y
  exact .of_first l (PathTests.missing l.atEnd (a.miss k h l))

theorem represents.of_end (k : Blue b) (l : Blue c) (h : AtEnd M c H) :
    ∃ x : Node M b, side x = c ∧ represents x H := by
  have e : c = b ∨ c = 7 - b := by unfold Blue at k l; omega
  rcases e with rfl|rfl
  · exact ⟨.inl (vertex h),rfl,mem_vertex h⟩
  exact ⟨.inr (vertex h),rfl,mem_vertex h⟩

theorem Occurs.covers (k : Blue b) (l : Blue c) (r : Red d) (P : Ultrafilter X) :
    ∃ x : Node M b, side x = c ∧ Occurs P x d := by
  obtain ⟨u,t⟩ := (generic_profile (M := M) k P).exists
  obtain ⟨p,h,w⟩ := UnsignedEnd.extremeProbe (M := M) l r u
  let H := (PageCover.Probe.U X).map p.val
  have g : AtEnd M c H := fun F ↦ h F
  obtain ⟨x,eq,s⟩ := represents.of_end k l g
  have v : ∀ᶠ y in H, M.L u y = d := (EndColumn.read p u).mono fun _ z ↦ z.trans w
  exact ⟨x,eq,(t x d).mp (.of_first s (firstPureOfEventually v))⟩

theorem Occurs.local_signs (k : Blue b) (t : (graph M b).Adj x y)
    (r : Red d) (s : Red e) (a : Occurs P x d) (q : Occurs P y e) :
    e = 3 - d ∧ ∀ z, Fixed x y z → d = z := by
  obtain ⟨u,⟨H,h,i⟩,L,l,j⟩ := (a.and q).exists
  have f := h.neighbour l k t
  have b' := side_blue k x
  have g := f.2.redFirst b' h.atEnd f.1
  have cyc := triangle M (pure u) H L
  rw [i,j] at cyc
  have c := red_cycle r g s cyc
  exact ⟨c.2,fun z sign ↦ c.1.trans (sign H L h l _ (separate M H L))⟩

private theorem misses_at (k : Blue b) (h : represents x H)
    (win : Window M W (side x)) (mark : first M H W = side x)
    (r : Red (first M (pure u) W)) (a : Comparable x z) :
    ¬ Occurs (pure u) z (first M (pure u) W) := by
  intro t
  obtain ⟨Q,q,s⟩ := Occurs.pure_iff.mp t
  have e := q.atEnd
  rw [← a.same k] at e
  have l := side_blue k x
  have m := win.mark l r e rfl s
  exact a.miss k h q (JointRed.symm ⟨_,opposite_marks l h.atEnd m mark,separate M Q H⟩)

theorem Occurs.blocked (k : Blue b) (t : (graph M b).Adj x y)
    (a : Occurs P x (side x)) (q : Occurs P y (side y)) :
    ∃ d, Red d ∧ ∀ z, Comparable x z ∨ Comparable y z → ¬ Occurs P z d := by
  obtain ⟨u,g⟩ := (generic_profile (M := M) k P).exists
  obtain ⟨H,h,i⟩ := pure_iff.mp ((g x _).mpr a)
  obtain ⟨L,l,j⟩ := pure_iff.mp ((g y _).mpr q)
  have f := h.neighbour l k t
  have b' := side_blue k x
  obtain ⟨W,w⟩ := f.2.separation b' h.atEnd f.1
  have win := (w.arch b').window b'
  have r : Red (first M (pure u) W) := by
    rcases mark_cases M (pure u) b' w.free with e|e|e
    · exact e
    · have bad := triangle M (pure u) L W
      rw [j,CrossingGraph.opposite k t,w.right,e] at bad
      generalize side x = s at b' bad
      rcases b' with rfl|rfl <;> contradiction
    have bad := triangle M (pure u) H W
    rw [i,w.left,e] at bad
    generalize side x = s at b' bad
    rcases b' with rfl|rfl <;> contradiction
  refine ⟨_,r,fun z hz o ↦ ?_⟩
  have v := (g z _).mpr o
  rcases hz with hx|hy
  · exact misses_at k h win w.left r hx v
  exact misses_at k l (by rw [CrossingGraph.opposite k t]; exact win.flip b')
    (by rw [CrossingGraph.opposite k t]; exact w.right) r hy v

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
