/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.AnchoredColours
public import Solution.Theory.RA79.FiniteCopies

/-!
# An arbitrary ordered pattern of colours with one fixed neighbour

Choose one term of each successive pair according to the desired colour.
Finite sets of positions suffice for the extension construction. Every
finite label matrix in the extension already occurs in the old network.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion
universe u v
variable {X : Type u} {M : code.Rep X} {a b : ℕ}

/-- The point z and the two possible labels from it are fixed before
choosing any ordered set of positions and any prescribed colouring.
The extension can depend on the ordered set and colouring. -/
theorem AnchoredColours.ordered (h : AnchoredColours M b a) :
    ∃ (z : X) (r : ℕ), Red r ∧ ∀ (I : Type v) [LinearOrder I] (redAt : I → Prop),
      ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y) (p : Y) (s : I → Y),
        Function.Injective e ∧ (∀ x y, R.L (e x) (e y) = M.L x y) ∧ FiniteCopies M R ∧
        (∀ i, R.L (s i) p = a) ∧ (∀ i j, i < j → R.L (s i) (s j) = b) ∧
        (∀ i, redAt i → R.L (e z) (s i) = r) ∧ (∀ i, ¬ redAt i → R.L (e z) (s i) = b) ∧
        ∀ t i, Red (R.L (e t) (s i)) ∨ R.L (e t) (s i) = b := by
  classical
  obtain ⟨D,z,r,ra,anchor,chains⟩ := h
  refine ⟨z,r,ra,?_⟩
  intro I _ redAt
  choose x y mem col ord using chains
  let J := Finset X × Finset I
  let U := Ultrafilter.of (atTop : Filter J)
  let R := Extension.rep M U
  let e : X → Germ (U : Filter J) X := Germ.const
  let pos (F : J) (i : I) := (F.2.filter (· < i)).card
  have large (F : J) : ∀ᶠ G in U, F ≤ G :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  have lt {i j : I} (ij : i < j) : ∀ᶠ F in U, pos F i < pos F j := by
    apply (large (∅,{i})).mono
    intro F sub
    apply Finset.card_lt_card (s := F.2.filter (· < i)) (t := F.2.filter (· < j))
    constructor
    · intro t ht
      obtain ⟨m,n⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨m,n.trans ij⟩
    intro back
    exact (lt_irrefl i) (Finset.mem_filter.mp
      (back (Finset.mem_filter.mpr ⟨sub.2 (Finset.mem_singleton_self _),ij⟩))).2
  let s (i : I) (F : J) := if redAt i then x F.1 (pos F i) else y F.1 (pos F i)
  have get (F : J) : ∃ p, ∀ i ∈ F.2, M.L (s i F) p = a := by
    have good : ∀ t ∈ F.2.image (fun i ↦ s i F), D t := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      unfold s
      split
      · exact (mem _ _).1
      exact (mem _ _).2.1
    obtain ⟨p,w⟩ := anchor _ good
    exact ⟨p,fun i m ↦ w _ (Finset.mem_image_of_mem _ m)⟩
  choose p w using get
  have old : ∀ t u, R.L (e t) (e u) = M.L t u := Extension.preserves M U
  have inj : Function.Injective e := fun t u eq ↦ (M.eq_zero_iff t u).mp
    ((old t u).symm.trans ((R.eq_zero_iff _ _).mpr eq))
  refine ⟨_,R,e,Germ.ofFun p,fun i ↦ Germ.ofFun (s i),inj,old,Extension.copies M U,
    fun i ↦ Extension.label_eq M U ((large (∅,{i})).mono fun F sub ↦
      w F i (sub.2 (Finset.mem_singleton_self _))),?_,?_,?_,?_⟩
  · intro i j ij
    apply Extension.label_eq M U
    apply (lt ij).mono
    intro F h
    obtain ⟨xx,xy,yx,yy⟩ := ord F.1 _ _ h
    simp only [s]
    split <;> split <;> assumption
  · intro i yes
    exact Extension.label_eq M U (x := fun _ ↦ z) (y := s i)
      (Eventually.of_forall fun F ↦ by simpa only [s,ite_eq_left yes] using (col F.1 (pos F i)).1)
  · intro i no
    exact Extension.label_eq M U (x := fun _ ↦ z) (y := s i)
      (Eventually.of_forall fun F ↦ by simpa only [s,ite_eq_right no] using (col F.1 (pos F i)).2.1)
  intro t i
  obtain ⟨F,sub,lab⟩ := ((large ({t},∅)).and (Extension.labels M U (fun _ ↦ t) (s i))).exists
  change M.L t (s i F) = R.L (e t) (Germ.ofFun (s i)) at lab
  rw [← lab]
  have mt : t ∈ F.1 := sub.1 (Finset.mem_singleton_self _)
  unfold s
  split
  · exact (mem _ _).2.2.1 _ mt
  exact (mem _ _).2.2.2 _ mt

end RACatalog.S0N2.RA79
