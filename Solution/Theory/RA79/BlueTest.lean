/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BlueDiameter

/-! # Finite witnesses to blue connectivity -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion

variable {X : Type*} {M : code.Rep X} {W : X → Prop} {x y : X} {l : ℕ}

/-- For fixed endpoints the paths can also be confined to a finite
set independent of the deletion. Only independence on that set matters. -/
def BlueTest (M : code.Rep X) (N : ℕ) (G : Finset X) (x y : X) :=
  ∀ A : X → Prop, Independent M (fun t ↦ t ∈ G ∧ A t) → ¬ A x → ¬ A y →
    ∃ l ≤ N, BlueWalk M (fun t ↦ t ∉ G ∨ A t) x l y

namespace BlueWalk

theorem restrictDeletion {D : X → Prop} (w : BlueWalk M W x l y)
    (sub : ∀ i, D i → W i) : BlueWalk M D x l y := by
  induction w with
  | nil => exact .nil
  | snoc _ u v e ih => exact ih.snoc (mt (sub _) u) (mt (sub _) v) e

theorem localize {f : Filter (Finset X)} {A : Finset X → X → Prop}
    (w : BlueWalk M W x l y) (test : ∀ v, ¬ W v → ∀ᶠ G in f, v ∈ G ∧ ¬ A G v) :
    ∀ᶠ G in f, BlueWalk M (fun t ↦ t ∉ G ∨ A G t) x l y := by
  induction w with
  | nil => exact Eventually.of_forall fun _ ↦ .nil
  | snoc _ u v e ih =>
    filter_upwards [ih,test _ u,test _ v] with G p h k
    exact p.snoc (by simp [h.1,h.2]) (by simp [k.1,k.2]) e

end BlueWalk

theorem BlueTest.enlarge {N : ℕ} {F G : Finset X} (test : BlueTest M N F x y)
    (sub : F ⊆ G) : BlueTest M N G x y := by
  intro A a u v
  obtain ⟨l,h,p⟩ := test A (fun i j m n ↦ a i j ⟨sub m.1,m.2⟩ ⟨sub n.1,n.2⟩) u v
  exact ⟨l,h,p.restrictDeletion fun _ e ↦ e.imp_left (mt (@sub _))⟩

theorem BlueTest.exists_set {N : ℕ}
    (bound : ∀ W, Independent M W → ∀ x y, ¬ W x → ¬ W y →
      ∃ l ≤ N, BlueWalk M W x l y) (x y : X) : ∃ G, BlueTest M N G x y := by
  classical
  by_contra no
  unfold BlueTest at no
  push Not at no
  choose A a u v bad using no
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have mem (t : X) : ∀ᶠ G in f, t ∈ G :=
    ((eventually_ge_atTop ({t} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ sub ↦ sub (Finset.mem_singleton_self t)
  let W (t) := ∀ᶠ G in f, A G t
  have ind : Independent M W := by
    intro i j hi hj
    obtain ⟨G,⟨p,q⟩,r,s⟩ := (((mem i).and hi).and ((mem j).and hj)).exists
    exact a G i j ⟨p,q⟩ ⟨r,s⟩
  have out (t : X) (h : ∀ G, ¬ A G t) : ¬ W t := by
    intro m
    obtain ⟨G,e⟩ := (show ∀ᶠ G in f, A G t from m).exists
    exact h G e
  obtain ⟨l,b,p⟩ := bound W ind x y (out x u) (out y v)
  have test (t : X) (m : ¬ W t) : ∀ᶠ G in f, t ∈ G ∧ ¬ A G t := by
    refine (mem t).and (Ultrafilter.frequently_iff_eventually.mp ?_)
    change ¬ ∀ᶠ G in f, ¬ ¬ A G t
    simpa [W] using m
  obtain ⟨G,w⟩ := (p.localize test).exists
  exact bad G l b w

theorem finiteBlueTests (n : ¬ Colourable M 5) :
    ∃ N, ∀ F : Finset X, ∃ G : Finset X, F ⊆ G ∧
      ∀ x ∈ F, ∀ y ∈ F, BlueTest M N G x y := by
  classical
  obtain ⟨N,bound⟩ := blueDiameter n
  choose D test using BlueTest.exists_set bound
  refine ⟨N,fun F ↦ ⟨F ∪ F.biUnion (fun x ↦ F.biUnion (D x)),Finset.subset_union_left,?_⟩⟩
  intro x hx y hy
  exact (test x y).enlarge fun i hi ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr ⟨y,hy,hi⟩⟩)

end RACatalog.S0N2.RA79
