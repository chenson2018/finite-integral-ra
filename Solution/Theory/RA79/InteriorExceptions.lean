/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndAlternatives

/-! # Ordered exceptions invisible to every end limit -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Vertex
variable {X : Type*} {M : code.Rep X} {A B C : X → Prop} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- The same sample works for points approaching C and limits approaching C. -/
theorem Limit.testFamily (c : Limit M C) {S : Set (Vertex M)} (small : S.Finite) :
    ∃ E : Finset X, ∀ D, Limit M D → (∀ t ∈ E, C t ↔ D t) →
      ∀ J ∈ S, From M D J.val ↔ From M C J.val := by
  classical
  let := small.fintype
  choose F test using fun i : ↥S ↦ c.nearContact free i.val.property
  refine ⟨Finset.univ.biUnion F,fun D d h J j ↦ ?_⟩
  let i : ↥S := ⟨J,j⟩
  exact test i D d (fun t m ↦ h t (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩))

/-- The inner limits are outside the specified family. Their contacts
with the family are exactly those of C. The actual points in each row
also have that membership pattern. -/
structure UniformExceptions (M : code.Rep X) (b : ℕ) (A B C : X → Prop)
    (S : Set (Vertex M)) (E : Finset X) where
  x : ℕ → X
  y : ℕ → ℕ → X
  v : X
  D : ℕ → Vertex M
  chain : BlueChain M x
  exception : ∀ i, ExceptionAt M b A B C (x i) (D i).val
  fresh : ∀ i, D i ∉ S
  limits : ∀ i j, (D i).val (x j) ↔ i ≠ j
  anchor : ∀ i, x i ∉ E ∧ ∀ t ∈ E, (B t ↔ Red (M.L t (x i))) ∧
    (Red (M.L t (x i)) ∨ M.L t (x i) = b)
  middle : ∀ i n, BetweenEnds M b A B C E (x i) v (y i n)
  contact : ∀ i, ∀ J ∈ S, ((D i).Adj J ↔ From M C J.val) ∧
    (J.val (x i) ↔ From M B J.val) ∧ ∀ n, J.val (y i n) ↔ From M C J.val
  table : ∀ i j n, Red (M.L (x j) (y i n)) ↔ i ≠ j
  order : ∀ i n j m, i+n < j+m → M.L (y j m) (y i n) = b

include free in
theorem Accumulation.uniform (p : Accumulation M b A B C) (blue : Blue b)
    (a : Limit M A) (s : Limit M B) {S : Set (Vertex M)} (small : S.Finite) (E : Finset X) :
    Nonempty (UniformExceptions M b A B C S E) := by
  classical
  obtain ⟨F,f⟩ := observe free small ⟨B,s⟩
  obtain ⟨G,g⟩ := observe free small ⟨C,p.via.limit⟩
  obtain ⟨H,h⟩ := p.via.limit.testFamily free small
  obtain ⟨x,y,v,P,bx,k,e,r,z,t,o⟩ := p.tracked free blue a s (E ∪ F ∪ G ∪ H)
  let D (i : ℕ) : Vertex M := ⟨P i,(e i).1.anchor.limit⟩
  have test (i) := f (x i) (fun m ↦ (k i).2.2.2.1 (by simp [m]))
    (fun u m ↦ ((k i).2.2.2.2 u (by simp [m])).1)
  refine ⟨x,y,v,D,bx,fun i ↦ (e i).1,fun i l ↦ ?_,r,fun i ↦ ?_,fun i n ↦ ?_,
    fun i J j ↦ ?_,t,o⟩
  · have db : (D i).Adj ⟨B,s⟩ := (e i).1.sees
    exact (e i).1.omitted ((test i _ l).mpr (db.symm free))
  · exact ⟨fun m ↦ (k i).2.2.2.1 (by simp [m]),fun u m ↦ (k i).2.2.2.2 u (by simp [m])⟩
  · obtain ⟨u,w,q,l,m,j,d,bj,good⟩ := (z i n).1
    exact ⟨u,w,q,l,m,j,d,bj,fun u m ↦ good u (by simp [m])⟩
  refine ⟨h _ (D i).property (fun u m ↦ (e i).2 u (by simp [m])) J j,test i J j,fun n ↦ ?_⟩
  exact g (y i n) (fun m ↦ (z i n).2.1 (by simp [m]))
    (fun u m ↦ (z i n).2.2 u (by simp [m])) J j

include free in
theorem EndAccumulation.interior (p : EndAccumulation M)
    (finite : ∀ d, Blue d → Set.Finite {I : Vertex M | I.EndAt d}) :
    ∃ b A B C, Blue b ∧ EndLimit M A (7 - b) ∧ EndLimit M B b ∧ From M A B ∧
      OnlyCentre M b A B C ∧ Accumulation M b A B C ∧
      ∀ E : Finset X,
        Nonempty (UniformExceptions M b A B C {J : Vertex M | J.EndAt 3 ∨ J.EndAt 4} E) := by
  obtain ⟨d,P,Q,R,h,a,s,e,k,w⟩ := p
  exact ⟨d,P,Q,R,h,a,s,e,k,w,w.uniform free h a.limit s.limit
    ((finite 3 (.inl rfl)).union (finite 4 (.inr rfl)))⟩

end RACatalog.S0N2.RA79.PageCover
