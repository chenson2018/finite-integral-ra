/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LimitCentre
public import Solution.Theory.RA79.SignedLimits

/-! # The graph of limiting neighbourhoods as a finite quotient -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {x y : X}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : Set.Finite {B | Limit M B})

/-- A point has the membership pattern predicted by the neighbours of A.
Different supports with the same neighbours can give the same cell. -/
def Cell (M : code.Rep X) (A : X → Prop) (x : X) :=
  Limit M A ∧ ∀ B, Limit M B → (B x ↔ From M A B)

include free fin in
theorem Limit.cellTest (a : Limit M A) : Forces M A (Cell M A) := by
  classical
  let I := {B | Limit M B}
  let := fin.fintype
  have test (i : ↥I) : Forces M A (fun x ↦ i.val x ↔ From M A i.val) := by
    by_cases adj : From M A i.val
    · obtain ⟨F,t⟩ := ((contact free a i.property).mp adj).reciprocal free (fun _ h ↦ h)
      exact ⟨F,fun z o e ↦ iff_of_true (t z o e) adj⟩
    have n := adj
    unfold From at n
    push Not at n
    obtain ⟨F,t⟩ := n
    refine ⟨F,fun z o e ↦ iff_of_false (fun h ↦ ?_) adj⟩
    obtain ⟨u,m,r⟩ := t z o h
    have := e u m
    tauto
  choose F t using test
  refine ⟨Finset.univ.biUnion F,fun z o e ↦ ⟨a,fun B b ↦ ?_⟩⟩
  let i : ↥I := ⟨B,b⟩
  have sub : F i ⊆ Finset.univ.biUnion F := fun _ m ↦
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩
  exact t i z (fun m ↦ o (sub m)) (fun u m ↦ e u (sub m))

theorem finiteOutsideCells (M : code.Rep X) (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (fin : Set.Finite {B | Limit M B}) : Set.Finite {x | ¬ ∃ A, Cell M A x} := by
  by_contra inf
  obtain ⟨A,a⟩ := fromInfinite M inf
  obtain ⟨F,t⟩ := a.limit.cellTest free fin
  obtain ⟨z,o,n,e⟩ := a F
  exact n ⟨_,t z o e⟩

include free in
/-- Both extra and missing red edges form a finite set at each point. -/
theorem Cell.finiteErrors (h : Cell M A x) :
    Set.Finite {y | ¬ (A y ↔ Red (M.L x y))} := by
  classical
  by_contra inf
  obtain ⟨B,b⟩ := fromInfinite M inf
  have eq := (h.2 B b.limit).trans (contact free h.1 b.limit)
  by_cases bx : B x
  · obtain ⟨F,t⟩ := ((contact free h.1 b.limit).mpr (eq.mp bx)).reciprocal free (fun _ r ↦ r)
    obtain ⟨y,o,n,e⟩ := b (insert x F)
    exact n (iff_of_true (t y (fun m ↦ o (Finset.mem_insert_of_mem m))
      (fun u m ↦ e u (Finset.mem_insert_of_mem m))) ((e x (by simp)).mp bx))
  apply bx
  apply eq.mpr
  intro F
  obtain ⟨y,o,n,e⟩ := b (insert x F)
  refine ⟨y,fun m ↦ o (Finset.mem_insert_of_mem m),?_,
    fun u m ↦ e u (Finset.mem_insert_of_mem m)⟩
  by_contra bad
  exact n (iff_of_false bad (mt (e x (by simp)).mpr bx))

/-- A red edge can be separated in either order by a support at either end. -/
theorem privateEnd (r : Red (M.L x y)) {b : ℕ} (blue : b = 3 ∨ b = 4) :
    ∃ C, EndLimit M C b ∧ C x ∧ ¬ C y := by
  classical
  choose z hit side using extreme M r blue x
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨C,_,e⟩ := cluster (fun F t ↦ Red (M.L t (z F))) U
  refine ⟨C,fun F ↦ ?_,?_⟩
  · have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    obtain ⟨G,s,g⟩ := (sub.and (e F)).exists
    refine ⟨z G,fun m ↦ ?_,fun t h ↦ ⟨g t h,side G t (s h)⟩⟩
    have := side G _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  obtain ⟨G,g⟩ := (e {x,y}).exists
  exact ⟨(g x (by simp)).mpr ((hit G).symm ▸ r),
    mt (g y (by simp)).mp (comparable M r rfl (hit G))⟩

theorem Cell.privateNeighbour (h : Cell M A x) (k : Cell M B y) (r : Red (M.L x y))
    {b : ℕ} (blue : b = 3 ∨ b = 4) :
    ∃ C, EndLimit M C b ∧ From M A C ∧ ¬ From M B C := by
  obtain ⟨C,c,u,v⟩ := privateEnd r blue
  exact ⟨C,c,(h.2 C c.limit).mp u,mt (k.2 C c.limit).mpr v⟩

theorem cellIndependent (M : code.Rep X) (A : X → Prop) : Independent M (Cell M A) := by
  intro x y h k r
  obtain ⟨_,_,p,n⟩ := h.privateNeighbour k r (.inl rfl)
  exact n p

include free fin in
theorem noCellLoop (a : Limit M A) : ¬ From M A A := by
  intro loop
  have f := (a.cellTest free fin).fromLimit a
  obtain ⟨x,_,h,_⟩ := f ∅
  obtain ⟨y,_,k,e⟩ := f {x}
  exact cellIndependent M A x y h k ((e x (by simp)).mp ((h.2 _ a).mpr loop))

end RACatalog.S0N2.RA79.PageCover
