/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndContacts

/-! # End tests for arbitrary ultrafilters and internal red directions -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter
variable {X ι : Type*} {M : code.Rep X} {A B C : X → Prop} {b : ℕ}

theorem EndForces.pair (a : EndForces M A B b) (c : EndForces M A C b) :
    EndForces M A (fun x ↦ B x ∧ C x) b := by
  classical
  obtain ⟨F,f⟩ := a
  obtain ⟨G,g⟩ := c
  exact ⟨F ∪ G,fun z o e ↦ ⟨f z (fun m ↦ o (Finset.mem_union_left _ m))
    (fun u m ↦ e u (Finset.mem_union_left _ m)),g z (fun m ↦ o (Finset.mem_union_right _ m))
    (fun u m ↦ e u (Finset.mem_union_right _ m))⟩⟩

theorem EndFrom.meet (a : EndFrom M A B b) (c : EndForces M A C b) :
    EndFrom M A (fun x ↦ B x ∧ C x) b := by
  classical
  obtain ⟨F,f⟩ := c
  intro G
  obtain ⟨z,o,u,p,h⟩ := a (F ∪ G)
  exact ⟨z,fun m ↦ o (Finset.mem_union_right _ m),
    ⟨u,f z (fun m ↦ o (Finset.mem_union_left _ m)) (fun x m ↦
      ⟨p x (Finset.mem_union_left _ m),h x (Finset.mem_union_left _ m)⟩)⟩,
    fun x m ↦ p x (Finset.mem_union_right _ m),fun x m ↦ h x (Finset.mem_union_right _ m)⟩

variable (all : EndReflection M) (k : Blue b)

/-- Red contact with an end commutes with taking an arbitrary ultrafilter
limit of points, including principal ultrafilters. -/
theorem endUltrafilterTest (B : X → Prop) (U : Ultrafilter ι) (x : ι → X)
    (front : (∀ᶠ i in (U : Filter ι), B (x i)) → ∀ {P}, From M P B → EndForces M B P b)
    (back : ¬ (∀ᶠ i in (U : Filter ι), B (x i)) → ∀ {P}, EndFrom M B P b → Forces M P B) :
    EndForces M B (fun t ↦ (∀ᶠ i in (U : Filter ι), Red (M.L (x i) t)) ↔
      ∀ᶠ i in (U : Filter ι), B (x i)) b := by
  classical
  by_cases hit : ∃ z, ∀ᶠ i in (U : Filter ι), x i = z
  · obtain ⟨z,h⟩ := hit
    refine ⟨{z},fun t _ e ↦ ?_⟩
    have p := (e z (by simp)).1
    exact ⟨fun r ↦ (h.and r).mono fun i w ↦ by rw [w.1]; exact p.mpr (w.1 ▸ w.2),
      fun r ↦ (h.and r).mono fun i w ↦ by rw [w.1]; exact p.mp (w.1 ▸ w.2)⟩
  push Not at hit
  obtain ⟨A,_,s⟩ := cluster (fun i t ↦ Red (M.L t (x i))) U
  have fresh (F : Finset X) : ∀ᶠ i in (U : Filter ι), x i ∉ F := by
    have h : ∀ᶠ i in (U : Filter ι), ∀ z ∈ F, x i ≠ z :=
      (eventually_all_finset F).mpr fun z _ ↦
        hit z
    exact h.mono fun _ t m ↦ t _ m rfl
  have lift {D : X → Prop} (p : ∀ᶠ i in (U : Filter ι), D (x i)) : From M A D := by
    intro F
    obtain ⟨i,o,u,v⟩ := ((fresh F).and (p.and (s F))).exists
    exact ⟨_,o,u,v⟩
  have red (t : X) : (∀ᶠ i in (U : Filter ι), Red (M.L (x i) t)) ↔ A t := by
    constructor
    · intro r
      obtain ⟨i,g,h⟩ := ((s {t}).and r).exists
      exact (g t (by simp)).mpr (reverseRed M h)
    exact fun h ↦ (s {t}).mono fun _ g ↦ reverseRed M ((g t (by simp)).mp h)
  by_cases p : ∀ᶠ i in (U : Filter ι), B (x i)
  · obtain ⟨F,f⟩ := front p (lift p)
    exact ⟨F,fun t o e ↦ iff_of_true ((red t).mpr (f t o e)) p⟩
  have n : ¬ EndFrom M B A b := by
    intro e
    obtain ⟨F,f⟩ := back p e
    exact p (((fresh F).and (s F)).mono fun i u ↦ f _ u.1 u.2)
  unfold EndFrom Samples at n
  push Not at n
  obtain ⟨F,f⟩ := n
  refine ⟨F,fun t o e ↦ iff_of_false (fun m ↦ ?_) p⟩
  obtain ⟨z,u,v,w⟩ := f t o ((red t).mp m) (fun z i ↦ (e z i).1)
  exact w ((e z u).2.resolve_left v)

include all k in
/-- Red contact with an end commutes with taking an arbitrary ultrafilter
limit of points, including principal ultrafilters. -/
theorem endUltrafilterLocal (B : X → Prop) (U : Ultrafilter ι) (x : ι → X)
    (back : ¬ (∀ᶠ i in (U : Filter ι), B (x i)) → ∀ {P}, EndFrom M B P b → Forces M P B) :
    EndForces M B (fun t ↦ (∀ᶠ i in (U : Filter ι), Red (M.L (x i) t)) ↔
      ∀ᶠ i in (U : Filter ι), B (x i)) b :=
  endUltrafilterTest B U x (fun _ {_} h ↦ h.forceEnd all k) back

include all k in
theorem EndFrom.positiveCover (a : EndFrom M A B b) :
    ∃ F : Finset X, (∀ t ∈ F, B t) ∧ ∀ x, A x → ∃ t ∈ F, Red (M.L x t) := by
  classical
  by_contra! no
  choose x u p using fun F : Finset X ↦
    no (F.filter B) (fun t m ↦ (Finset.mem_filter.mp m).2)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  have hit : ∀ᶠ i in (U : Filter (Finset X)), A (x i) := Eventually.of_forall u
  obtain ⟨t,_,⟨m,h⟩,_⟩ :=
    a.meet (endUltrafilterLocal all k A U x (fun n ↦ (n hit).elim)) ∅
  have mem := (eventually_ge_atTop ({t} : Finset X)).filter_mono (Ultrafilter.of_le
    (atTop : Filter (Finset X)))
  obtain ⟨F,f,w⟩ := (mem.and (h.mpr hit)).exists
  exact p F t (Finset.mem_filter.mpr ⟨f (Finset.mem_singleton_self t),m⟩) w

omit all in
include k in
theorem endUltrafilter (h : EndAgreement M) (B : X → Prop) (U : Ultrafilter ι) (x : ι → X) :
    EndForces M B (fun t ↦ (∀ᶠ i in (U : Filter ι), Red (M.L (x i) t)) ↔
      ∀ᶠ i in (U : Filter ι), B (x i)) b :=
  endUltrafilterLocal h.reflect k B U x (fun _ {_} e ↦ e.force h)

include k in
/-- Finitely many of the prescribed end samples distinguish every
point of the support from every point outside it, in that order. -/
theorem EndFrom.positiveTest (h : EndAgreement M) (a : EndFrom M A B b) :
    ∃ F : Finset X, (∀ t ∈ F, B t) ∧ ∀ x y, A x → ¬ A y →
      ∃ t ∈ F, Red (M.L x t) ∧ ¬ Red (M.L y t) := by
  classical
  by_contra! no
  choose x y u v p using fun F : Finset X ↦
    no (F.filter B) (fun t m ↦ (Finset.mem_filter.mp m).2)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨t,_,⟨m,h,l⟩,_⟩ :=
    a.meet ((endUltrafilter k h A U x).pair (endUltrafilter k h A U y)) ∅
  have w := h.mpr (Eventually.of_forall u)
  have mem := (eventually_ge_atTop ({t} : Finset X)).filter_mono (Ultrafilter.of_le
    (atTop : Filter (Finset X)))
  obtain ⟨F,f⟩ := (l.mp ((mem.and w).mono fun F z ↦
    p F t (Finset.mem_filter.mpr ⟨z.1 (Finset.mem_singleton_self t),m⟩) z.2)).exists
  exact v F f

end RACatalog.S0N2.RA79.PageCover
