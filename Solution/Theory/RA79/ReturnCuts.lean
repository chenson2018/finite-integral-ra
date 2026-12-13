/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReturnOrder
public import Solution.Theory.RA79.TwoChains

/-! # Recurring cuts on centres with both returning signs -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {p x y z : X}
  (k : Blue b) (ind : Independent M W) (apart : ∀ q, L q → ¬ W q)

def Trace (M : code.Rep X) (L W : X → Prop) (b : ℕ) (S : Set X) :=
  (∀ x ∈ S, Both M L W b x) ∧ ∀ F : Finset X,
    OftenBetween M L W b fun q ↦ ∀ x ∈ F, Both M L W b x →
      (x ∈ S → M.L x q = b) ∧ (x ∉ S → M.L q x = b)

abbrev Traces (M : code.Rep X) (L W : X → Prop) (b : ℕ) :=
  {S : Set X // Trace M L W b S}

include k in
theorem Trace.lower {S : Set X} (t : Trace M L W b S) (ax : Both M L W b x)
    (xy : M.L x y = b) (m : y ∈ S) : x ∈ S := by
  classical
  obtain ⟨q,_,cut⟩ := t.2 {x,y} ∅
  exact by_contra fun n ↦ tri k xy ((cut y (by simp) (t.1 _ m)).1 m)
    ((cut x (by simp) ax).2 n)

include k in
theorem Trace.block {S : Set X} (t : Trace M L W b S) :
    Block M (fun x ↦ Both M L W b x ∧ x ∉ S) := by
  classical
  have get (F : Finset X) :
      ∃ h, ∀ x ∈ F, Both M L W b x → x ∉ S → Red (M.L x h) := by
    obtain ⟨q,⟨_,⟨h,_,hi,hq⟩,_⟩,e⟩ := t.2 F F
    exact ⟨h,fun x i a n ↦ (hi x i).resolve_right fun xh ↦ tri k xh hq ((e x i a).2 n)⟩
  choose h m using get
  exact limitBlock M (f := atTop) h fun x a ↦
    (eventually_ge_atTop ({x} : Finset X)).mono fun F sub ↦
      m F x (sub (Finset.mem_singleton_self _)) a.1 a.2

include k ind apart

theorem signTrace {d : ℕ} (r : Red d) (a : Both M L W b p) :
    ∃ S : Traces M L W b, p ∉ S.val ∧ ∀ x, Both M L W b x → M.L p x = d → x ∈ S.val := by
  classical
  choose G sub rule using avoid k ind apart
  choose q data using fun F ↦ splitSign k ind apart r (a d r) F (G F)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let u : Filter (Finset X) := U
  have : u.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let S := {x | Both M L W b x ∧ ∀ᶠ F in u, M.L x (q F) = b}
  have big (F : Finset X) : ∀ᶠ D in u, F ⊆ D :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  have t : Trace M L W b S := by
    refine ⟨fun x h ↦ h.1,fun F E ↦ ?_⟩
    have one (x) (ax : Both M L W b x) :
        ∀ᶠ D in u, (x ∈ S → M.L x (q D) = b) ∧ (x ∉ S → M.L (q D) x = b) := by
      by_cases m : x ∈ S
      · exact m.2.mono fun D e ↦ ⟨fun _ ↦ e,fun n ↦ (n m).elim⟩
      have n : ∀ᶠ D in u, M.L x (q D) ≠ b :=
        Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp fun h ↦ m ⟨ax,h⟩)
      filter_upwards [n,big {x}] with D miss sub'
      obtain ⟨l,⟨h,w,hi,hq⟩,_⟩ := (data D).1
      have i := sub' (Finset.mem_singleton_self _)
      have nr := rule D h w hi _ l hq x i ax
      have ne : x ≠ q D := by
        intro eq
        have bad := hi x (sub D i)
        rw [eq,flip M k hq] at bad
        unfold Red Blue at *
        omega
      have nz := mt (M.eq_zero_iff _ _).mp ne
      have lim : M.L x (q D) < 5 := M.lt _ _
      exact ⟨fun e ↦ (m e).elim,fun _ ↦
        (flip M (br k) (show M.L x (q D) = 7 - b by unfold Red Blue at *; omega)).trans (bd k)⟩
    have many : ∀ᶠ D in u, ∀ x ∈ F, Both M L W b x →
        (x ∈ S → M.L x (q D) = b) ∧ (x ∉ S → M.L (q D) x = b) := by
      refine (eventually_all_finset F).mpr fun x _ ↦ ?_
      by_cases ax : Both M L W b x
      · exact (one x ax).mono fun D h _ ↦ h
      exact Eventually.of_forall fun _ a ↦ (ax a).elim
    obtain ⟨D,s,e⟩ := ((big E).and many).exists
    exact ⟨q D,(data D).1.restrict (s.trans (sub D)),e⟩
  refine ⟨⟨S,t⟩,fun h ↦ ?_,fun x ax px ↦ ⟨ax,?_⟩⟩
  · obtain ⟨F,hp⟩ := h.2.exists
    have := flip M k (data F).2.1
    unfold Blue at k
    omega
  exact (big {x}).mono fun F i ↦ ((data F).2.2 x (i (Finset.mem_singleton_self _)) ax).1 px

include k in
omit ind apart in
private theorem crossTest (S T : Traces M L W b) (c : Cross S T) :
    ∃ F : Finset X, ∀ p q,
      (∀ x ∈ F, Both M L W b x → (x ∈ S.val → M.L x p = b) ∧ (x ∉ S.val → M.L p x = b)) →
      (∀ x ∈ F, Both M L W b x → (x ∈ T.val → M.L x q = b) ∧ (x ∉ T.val → M.L q x = b)) →
      Red (M.L p q) := by
  classical
  obtain ⟨x,sx,tx⟩ := Set.not_subset.mp (show ¬ S.val ⊆ T.val from c.1)
  obtain ⟨y,ty,sy⟩ := Set.not_subset.mp (show ¬ T.val ⊆ S.val from c.2)
  refine ⟨{x,y},fun p q i j ↦ diagonal M k ((i y (by simp) (T.property.1 _ ty)).2 sy)
    ((j y (by simp) (T.property.1 _ ty)).1 ty) ((j x (by simp) (S.property.1 _ sx)).2 tx)
    ((i x (by simp) (S.property.1 _ sx)).1 sx)⟩

theorem traceWidth (cov : ∀ x, L x ∨ H x ∨ W x) (cut : ∀ x y, H x → L y → M.L x y ≠ b)
    (wy : W y) (hz : H z) (nz : y ≠ z) : Narrow (Traces M L W b) := by
  classical
  intro A B C ab ac bc
  obtain ⟨I,i⟩ := crossTest k A B ab
  obtain ⟨J,j⟩ := crossTest k A C ac
  obtain ⟨K,o⟩ := crossTest k B C bc
  let F := I ∪ J ∪ K
  exact noThreeFamilies k ind apart cov cut wy hz nz (A.property.2 F) (B.property.2 F)
    (C.property.2 F)
    (fun p q a c ↦ i p q (fun x h ↦ a x (by simp [F,h])) (fun x h ↦ c x (by simp [F,h])))
    (fun p q a c ↦ j p q (fun x h ↦ a x (by simp [F,h])) (fun x h ↦ c x (by simp [F,h])))
    (fun p q a c ↦ o p q (fun x h ↦ a x (by simp [F,h])) (fun x h ↦ c x (by simp [F,h])))

end RACatalog.S0N2.RA79.IndependentCut
