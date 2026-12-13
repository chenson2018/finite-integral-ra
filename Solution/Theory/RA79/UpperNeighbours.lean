/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ExtremeCases

/-! # Extreme neighbours in the common upper region -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover
variable {X : Type*} {M : code.Rep X} {A B H : X → Prop} {b d : ℕ}

/-- If t lacks a red sign in A, this sign from t gives extreme
samples in the common upper region. First obtain one such point
above a given member of the region. Every sufficiently extreme
point of the same sign must be above that first one. -/
theorem UpperCut.neighbour (p : UpperCut M A B b) (k : Blue b) {t : X} (at' : A t)
    (r : Red d) (miss : ∀ z, A z → M.L t z ≠ d) :
    ∃ H, H t ∧ EndFrom M H (fun z ↦ Upper M A B b z ∧ M.L t z = d) b := by
  classical
  obtain ⟨v,u⟩ := p.inhabited
  have ne : t ≠ v := by rintro rfl; exact p.disjoint t at' (p.subset t u)
  obtain ⟨w,tw,vw⟩ := bracket M r k ne
  have uw := u.closed k vw fun h ↦ miss w h tw
  choose z tz high using fun F : Finset X ↦ extreme M r k t (insert w F)
  have top (F) : Upper M A B b (z F) :=
    uw.closed k ((high F w (by simp)).resolve_left (comparable M r tw (tz F)))
      fun h ↦ miss _ h (tz F)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨H,_,s⟩ := cluster (fun i x ↦ Red (M.L x (z i))) U
  obtain ⟨G,g⟩ := (s {t}).exists
  refine ⟨H,(g t (by simp)).mpr ((tz G).symm ▸ r),fun F ↦ ?_⟩
  have sub := (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le (atTop : Filter (Finset X)))
  obtain ⟨E,m,v⟩ := (sub.and (s F)).exists
  have h (x) (i : x ∈ F) := high E x (Finset.mem_insert_of_mem (m i))
  refine ⟨z E,fun o ↦ ?_,⟨top E,tz E⟩,v,h⟩
  have := h _ o
  rw [M.L_self] at this
  unfold Red at this
  omega

private theorem endContactsOfSubset {P Q R : X → Prop} (all : ∀ D, ReflectsAt M D b)
    (h : EndFrom M H Q b) (y : EndFrom M P R b) (sub : ∀ z, Q z → P z) :
    Forces M P H ∧ Forces M H P := by
  have a : EndFrom M H P b := by
    intro F
    obtain ⟨z,o,u,j⟩ := h F
    exact ⟨z,o,sub _ u,j⟩
  have bh := all H a
  have h : EndFrom M P H b := by
    classical
    obtain ⟨E,e⟩ := bh
    intro F
    obtain ⟨z,o,_,s,q⟩ := y (F ∪ E)
    exact ⟨z,fun m ↦ o (by simp [m]),e z (fun m ↦ o (by simp [m]))
      (fun w m ↦ s w (by simp [m])),fun w m ↦ s w (by simp [m]),fun w m ↦ q w (by simp [m])⟩
  exact ⟨bh,all P h⟩

def BelowUpper (M : code.Rep X) (A B : X → Prop) (b : ℕ) (P : X → Prop) :=
  EndFrom M P (fun z ↦ ¬ A z ∧ ¬ Upper M A B b z) b

theorem BelowUpper.contains {P : X → Prop} (y : BelowUpper M A B b P) (k : Blue b) :
    ∀ z, Upper M A B b z → P z := by
  classical
  intro z u
  obtain ⟨w,_,⟨n,v⟩,s,t⟩ := y {z}
  exact (s z (by simp)).mpr ((t z (by simp)).resolve_right fun e ↦ v (u.closed k e n))

/-- A red edge within the upper region rules out even one-way
ordinary contact between any two limits sampled below it. -/
theorem BelowUpper.independent {P Q : X → Prop} (k : Blue b)
    (y : BelowUpper M A B b P) (w : BelowUpper M A B b Q) (a : From M P Q) :
    Independent M (Upper M A B b) :=
  fun _ _ i j ↦ a.independentIntersection (EndFrom.fromSupport w).limit _ _
    ⟨y.contains k _ i,w.contains k _ i⟩ ⟨y.contains k _ j,w.contains k _ j⟩

/-- Every extreme limit sampled below the region contains the
entire region. Thus every pair across the two families of limits
has reciprocal contact, even for ordinary samples. -/
theorem upperContacts {P : X → Prop} (k : Blue b) (all : ∀ D, ReflectsAt M D b)
    (h : EndFrom M H (Upper M A B b) b)
    (y : BelowUpper M A B b P) :
    (∀ z, Upper M A B b z → P z) ∧ Forces M P H ∧ Forces M H P := by
  have sub := y.contains k
  exact ⟨sub,endContactsOfSubset all h y sub⟩

/-- Each point in A is in a limit H at the same end as B. Ordinary
samples of B and H hit one another. Ordinary samples of H and A
miss one another, even though the supports meet. -/
theorem UpperCut.contacts (p : UpperCut M A B b) (k : Blue b) (x : From M A B)
    (y : EndFrom M B (fun z ↦ ¬ A z) b) (nr : ¬ RootInExtension M)
    (all : ∀ D, ReflectsAt M D b) {t : X} (at' : A t) :
    ∃ H, H t ∧ EndFrom M H (Upper M A B b) b ∧ Forces M B H ∧ Forces M H B ∧
      Forces M A (fun z ↦ ¬ H z) ∧ Forces M H (fun z ↦ ¬ A z) := by
  obtain ⟨d,r,n⟩ := x.block t at'
  obtain ⟨H,ht,u⟩ := p.neighbour k at' r n
  have a : EndFrom M H B b := by
    intro F
    obtain ⟨z,o,v,j⟩ := u F
    exact ⟨z,o,p.subset _ v.1,j⟩
  obtain ⟨bh,hb⟩ := endContactsOfSubset all a y (fun _ h ↦ h)
  have af : ¬ From M A H := by
    intro q
    obtain ⟨F,f⟩ := q.forcesOfShared nr ⟨t,at',ht⟩
    obtain ⟨z,o,j,v⟩ := a.fromSupport F
    exact p.disjoint _ (f _ o v) j
  have hf : ¬ From M H A := fun q ↦ af ((q.forcesOfShared nr ⟨t,ht,at'⟩).fromLimit x.limit)
  refine ⟨H,ht,?_,bh,hb,forcesNotOfNotFrom af,forcesNotOfNotFrom hf⟩
  intro F
  obtain ⟨z,o,v,j⟩ := u F
  exact ⟨z,o,v.1,j⟩

end RACatalog.S0N2.RA79
