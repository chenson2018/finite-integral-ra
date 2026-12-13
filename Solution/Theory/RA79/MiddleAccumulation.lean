/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentreChoice
public import Solution.Theory.RA79.DefectRows

/-! # Failure of a prescribed centre forces accumulation at the middle -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop} {b : ℕ} {h : X}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

/-- At the fixed end point h the limit D is wrong about contact
with B. Elsewhere on any prescribed sample it can agree with C. -/
structure ExceptionAt (M : code.Rep X) (b : ℕ) (A B C : X → Prop)
    (h : X) (D : X → Prop) : Prop where
  anchor : Anchored M b A h D
  inside : A h ∧ C h ∧ ¬ B h
  omitted : ¬ D h
  sees : From M D B
  misses : ¬ From M D A
  separate : ¬ From M D C
  notEnd : ¬ EndLimit M D (7 - b)

/-- This accumulation is within the class of limits meeting B and
missing A, and even within the complement of the end of A. -/
structure Accumulation (M : code.Rep X) (b : ℕ) (A B C : X → Prop) : Prop where
  via : IteratedReturn M b A B C
  sees : From M C B
  misses : ¬ From M C A
  notEnd : ¬ EndLimit M C (7 - b)
  nearby : ∀ F : Finset X, ∃ h ∉ F, ∃ D, ExceptionAt M b A B C h D ∧
    ∀ t ∈ F, (B t ↔ Red (M.L t h)) ∧ (Red (M.L t h) ∨ M.L t h = b) ∧ (C t ↔ D t)

include free in
private theorem accumulate (blue : Blue b) (a : Limit M A) (l : Limit M B)
    (r : IteratedReturn M b A B C) (cb : From M C B) (ca : ¬ From M C A)
    (ne : ¬ EndLimit M C (7 - b)) : Accumulation M b A B C := by
  classical
  have c := r.limit
  obtain ⟨E,e⟩ := cb.reciprocal free (fun _ u ↦ u)
  obtain ⟨F,f⟩ := l.contactTest free l
  obtain ⟨G,g⟩ := c.nearContact free a
  obtain ⟨H,k⟩ := c.nearContact free l
  obtain ⟨I,t⟩ := c.nearContact free c
  refine ⟨r,cb,ca,ne,fun S ↦ ?_⟩
  obtain ⟨x,o,D,ax,d,u⟩ := r (E ∪ F ∪ G ∪ H ∪ I ∪ S)
  have cx := e x (fun m ↦ o (by simp [m])) (fun y m ↦ (u y (by simp [m])).1)
  have bx := f x (fun m ↦ o (by simp [m])) (fun y m ↦ (u y (by simp [m])).1)
  have da := mt (g D d.limit (fun y m ↦ (u y (by simp [m])).2.2)).mp ca
  have db := (k D d.limit (fun y m ↦ (u y (by simp [m])).2.2)).mpr cb
  have dc := mt (t D d.limit (fun y m ↦ (u y (by simp [m])).2.2)).mp (c.noLoop free)
  exact ⟨x,fun m ↦ o (by simp [m]),D,
    ⟨d,⟨ax,cx,mt bx.mp (l.noLoop free)⟩,d.omit blue,db,da,dc,d.notEnd free blue da⟩,
    fun y m ↦ u y (by simp [m])⟩

theorem Accumulation.notIsolated (p : Accumulation M b A B C) : ¬ Isolated M C := by
  rintro ⟨_,F,f⟩
  obtain ⟨x,_,D,d,e⟩ := p.nearby F
  have eq := f D d.anchor.limit (fun t m ↦ (e t m).2.2)
  exact d.omitted (eq ▸ d.inside.2.1)

include free in
/-- Arbitrarily far out at B, the exceptions can be arranged in an
infinite array in which each inner limit misses just its own anchor. -/
theorem Accumulation.array (p : Accumulation M b A B C) (E : Finset X) :
    ∃ (x : ℕ → X) (P : ℕ → X → Prop), BlueChain M x ∧
      (∀ i, ExceptionAt M b A B C (x i) (P i) ∧ x i ∉ E ∧ ∀ t ∈ E,
        (B t ↔ Red (M.L t (x i))) ∧ (Red (M.L t (x i)) ∨ M.L t (x i) = b) ∧
          (C t ↔ P i t)) ∧ ∀ i j, P i (x j) ↔ i ≠ j := by
  classical
  apply defectRows (C := C) (S := fun x D ↦ ExceptionAt M b A B C x D ∧ x ∉ E ∧
    ∀ t ∈ E, (B t ↔ Red (M.L t x)) ∧ (Red (M.L t x) ∨ M.L t x = b) ∧ (C t ↔ D t)) free
  intro F
  obtain ⟨h,o,D,d,e⟩ := p.nearby (E ∪ F)
  exact ⟨h,D,⟨d,fun m ↦ o (by simp [m]),fun t m ↦ e t (by simp [m])⟩,
    d.anchor.limit,d.inside.2.1,d.omitted,fun t m ↦ (e t (by simp [m])).2.2⟩

include free in
theorem lowCentreOrAccumulation (a : EndLimit M A 4) (l : EndLimit M B 3)
    (ab : From M A B) :
    (∃ C, Sampling M A B C true) ∨
      ∃ C, Sampling M A B C false ∧ Accumulation M 3 A B C := by
  have blue : Blue 3 := .inl rfl
  obtain ⟨C,r⟩ := iteratedReturn free blue a l ab
  rcases r.low.centres free l.limit r.limit ab with ⟨s,_⟩|⟨s,ca⟩
  · exact .inl ⟨C,s⟩
  have m : Centre M B A C := s.2.2.2.2
  exact .inr ⟨C,s,accumulate free blue a.limit l.limit r
    ((contact free l.limit r.limit).mp m.adjacent) ca (notLowMiddle r.low ca)⟩

include free in
theorem highCentreOrAccumulation (a : EndLimit M A 4) (l : EndLimit M B 3)
    (ab : From M A B) :
    (∃ C, Sampling M A B C false) ∨
      ∃ C, Sampling M A B C true ∧ Accumulation M 4 B A C := by
  have blue : Blue 4 := .inr rfl
  obtain ⟨C,r⟩ := iteratedReturn free blue l a ((contact free a.limit l.limit).mp ab)
  rcases r.high.centres free l.limit r.limit ab with ⟨s,cb⟩|⟨s,_⟩
  · have m : Centre M A B C := s.2.2.2.2
    exact .inr ⟨C,s,accumulate free blue l.limit a.limit r
      ((contact free a.limit r.limit).mp m.adjacent) cb (notHighMiddle r.high cb)⟩
  exact .inl ⟨C,s⟩

end RACatalog.S0N2.RA79.PageCover
