/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ExtremeCentre

/-! # The common upper region of all first columns -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion PageCover PageCover.Vertex
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {b c d : ℕ} {f g : X → ℕ}

theorem FirstColumn.red (a : FirstColumn M A B f c) {z} : A z ↔ Red (f z) := by
  classical
  obtain ⟨x,_,_,t,_,u⟩ := a {z}
  rw [← u z (by simp)]
  exact t z (by simp)

/-- For two limiting columns with the same red support the two
blue regions of a fixed direction are comparable by inclusion. -/
theorem FirstColumn.nested (a : FirstColumn M A B f c) (e : FirstColumn M A B g d)
    (k : Blue b) (dis : ∀ x, A x → ¬ B x) :
    (∀ z, f z = b → g z = b) ∨ (∀ z, g z = b → f z = b) := by
  classical
  by_contra! h
  obtain ⟨⟨z,p,q⟩,w,r,s⟩ := h
  have nz : ¬ A z := by rw [a.red,p]; unfold Red; omega
  have nw : ¬ A w := by rw [e.red,r]; unfold Red; omega
  obtain ⟨x,_,bx,_,_,u⟩ := a {z,w}
  obtain ⟨y,_,_,v,_,t⟩ := e {z,w,x}
  have zx := (u z (by simp)).trans p
  have wy := (t w (by simp)).trans r
  have xw := (flip M (br k) ((u w (by simp)).trans (show f w = 7-b by
    have := a.outside nw; omega))).trans (bd k)
  have yz := (flip M (br k) ((t z (by simp)).trans (show g z = 7-b by
    have := e.outside nz; omega))).trans (bd k)
  exact dis x ((v x (by simp)).mpr (diagonal M k xw wy yz zx)) bx

/-- Above every possible first column, with the orientation chosen
by the second end. -/
def Upper (M : code.Rep X) (A B : X → Prop) (b : ℕ) (z : X) :=
  ∀ f c, FirstColumn M A B f c → f z = 7 - b

theorem upperOrExtreme (x : From M A B) (k : Blue b) (dis : ∀ z, A z → ¬ B z) :
    (∃ z, Upper M A B b z) ∨ EndFrom M A B b := by
  classical
  by_cases h : ∃ z, Upper M A B b z
  · exact .inl h
  have co (F : Finset X) : ∃ f c, FirstColumn M A B f c ∧ ∀ z ∈ F, ¬ A z → f z = b := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨f,c,u⟩ := x.firstColumn
      exact ⟨f,c,u,by simp⟩
    | @insert z F _ ih =>
      obtain ⟨f,c,u,p⟩ := ih
      by_cases az : A z
      · exact ⟨f,c,u,by simpa [az] using p⟩
      have n : ¬ Upper M A B b z := fun v ↦ h ⟨z,v⟩
      unfold Upper at n
      push Not at n
      obtain ⟨g,d,v,j⟩ := n
      have gz : g z = b := by have := v.outside az; omega
      rcases u.nested v k dis with m|m
      · refine ⟨g,d,v,fun w i nw ↦ ?_⟩
        rcases Finset.mem_insert.mp i with rfl|i
        · exact gz
        exact m w (p w i nw)
      refine ⟨f,c,u,fun w i nw ↦ ?_⟩
      rcases Finset.mem_insert.mp i with rfl|i
      · exact m _ gz
      exact p w i nw
  right
  intro F
  obtain ⟨f,c,u,p⟩ := co F
  obtain ⟨z,o,q,t,_,r⟩ := u F
  refine ⟨z,o,q,t,fun w i ↦ or_iff_not_imp_left.mpr fun n ↦ ?_⟩
  exact (r w i).trans (p w i (mt (t w i).mp n))

theorem Upper.closed (k : Blue b) {z w} (u : Upper M A B b z)
    (zw : M.L z w = b) (nw : ¬ A w) : Upper M A B b w := by
  classical
  intro f c a
  obtain ⟨x,_,_,t,_,p⟩ := a {z,w}
  have xz := (flip M (br k) ((p z (by simp)).trans (u f c a))).trans (bd k)
  have xw := step M k xz zw (fun r ↦ nw ((t w (by simp)).mpr (reverseRed M r)))
  exact (p w (by simp)).symm.trans (flip M k xw)

/-- A limit of samples in the common upper region would give a
column with its own internal direction reversed. -/
theorem upperExcluded (y : EndFrom M B (fun z ↦ ¬ A z) b) (_k : Blue b)
    (nm : ¬ MixedHalf M) :
    Forces M A (fun z ↦ ¬ (B z ∧ Upper M A B b z)) := by
  apply forcesNotOfNotFrom
  intro p
  obtain ⟨f,c,a⟩ := p.firstColumn
  have v : FirstColumn M A B f c := by
    intro F
    obtain ⟨z,o,u,t,r⟩ := a F
    exact ⟨z,o,u.1,t,r⟩
  obtain ⟨z,_,⟨_,u⟩,_,e,_⟩ := a ∅
  have := v.direction y nm
  have := u f c v
  omega

/-- The region is nonempty and lies inside B. A finite test for A
excludes this entire region, which is upward closed off A. -/
structure UpperCut (M : code.Rep X) (A B : X → Prop) (b : ℕ) : Prop where
  disjoint : ∀ z, A z → ¬ B z
  inhabited : ∃ z, Upper M A B b z
  subset : ∀ z, Upper M A B b z → B z
  excluded : Forces M A (fun z ↦ ¬ Upper M A B b z)
  full : ∀ z, ¬ A z → ¬ B z → ∀ f c, FirstColumn M A B f c → f z = b

theorem upperCut (x : From M A B) (y : EndFrom M B (fun z ↦ ¬ A z) b) (k : Blue b)
    (nm : ¬ MixedHalf M) (nr : ¬ RootInExtension M) (na : ¬ EarlierExtreme M A b)
    (nb : ¬ EarlierExtreme M B b) : UpperCut M A B b := by
  have dis (z) (a : A z) (p : B z) : False :=
    nr (AnchoredHalf.extension (x.sharedRoot y.fromSupport a p))
  have ne := (upperOrExtreme x k dis).resolve_right fun p ↦ na ⟨B,p,y.fromSupport⟩
  have sub (z) (u : Upper M A B b z) : B z := by
    obtain ⟨f,c,h⟩ := x.firstColumn
    have e := u f c h
    have n : ¬ A z := by rw [h.red,e]; unfold Red; omega
    by_contra o
    have := h.outsideBoth nm nr k x y nb n o
    omega
  obtain ⟨F,v⟩ := upperExcluded y k nm
  exact ⟨dis,ne,sub,⟨F,fun z o t h ↦ v z o t ⟨sub z h,h⟩⟩,
    fun _ u v _ _ a ↦ a.outsideBoth nm nr k x y nb u v⟩

end RACatalog.S0N2.RA79
