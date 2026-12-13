/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OuterContacts

/-! # Propagation of a forced centre along mixed edges -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D H P Q : Vertex M} {b : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)
  (finite : ∀ e, Blue e → Set.Finite {I : Vertex M | I.EndAt e})

include free in
theorem Mid.link (m : Mid A B C b) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (G : Diagram M) (h : H.EndAt b) (p : P.EndAt b)
    (ah : A.Adj H) (ap : A.Adj P) (hp : ¬ H.Adj P) :
    G.arrow A H ↔ G.arrow A P := by
  rcases G.linkAlternatives free blue a with all|⟨none,_⟩
  · exact by_contra fun w ↦ hp ((all _ _ h p ah ap).mpr w)
  obtain ⟨K,k,ak,bk⟩ := m.openTriangle free blue a
  exact (none _ _ l k m.left ak bk).elim

include free in
/-- An independent opposite link at A determines the centre of every
mixed edge incident with any of its neighbours B. -/
theorem EmptyLink.propagateOpposite (n : A.EmptyLink b) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (ab : A.Adj B) (h : H.EndAt b) (ah : A.Adj H)
    (G : Diagram M) (diff : ¬ (G.arrow A B ↔ G.arrow A H))
    (q : Q.EndAt (7 - b)) (m : Mid Q B D b) : False := by
  obtain ⟨C,c⟩ := n.middle free blue a l ab
  obtain ⟨_,t⟩ := n.middle free blue a h ah
  have l' : B.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have h' : H.EndAt (7 - (7 - b)) := by rwa [bd blue]
  have hb := n H B h l ah ab
  have qh : ¬ Q.Adj H := by
    intro qh
    have eq := m.link free blue q l G h l qh m.left hb
    by_cases aq : A.Adj Q
    · have s := G.cycSign (m.left.symm free) (ab.symm free) (aq.symm free)
      have u := G.cycSign (qh.symm free) (ah.symm free) (aq.symm free)
      have v := G.reverse ab
      have w := G.reverse ah
      have x := G.reverse qh
      have y := G.reverse m.left
      clear * - eq s u v w x y diff
      tauto
    have s := c.link free (br blue) l' a G a q c.left (m.left.symm free) aq
    have u := t.link free (br blue) h' a G a q t.left (qh.symm free) aq
    have v := G.reverse ab
    have w := G.reverse ah
    have x := G.reverse qh
    have y := G.reverse m.left
    clear * - eq s u v w x y diff
    tauto
  have hd := m.covers free (fun z ↦ qh (z.symm free)) hb
  by_cases aq : A.Adj Q
  · have hc := c.sameEnd free (br blue) h' hb
    have db := (m.disjoint free m).1
    have da : ¬ D.Adj A := fun z ↦ m.misses free aq ab (z.symm free)
    have dc := c.covers free db da
    obtain ⟨K,ak,hk,_⟩ := mixedTriangle free blue a h ah
    have s := G.transfer c (ah.symm free) hc dc hd hk (ak.symm free)
    have u := (G.nextSign free blue h m c aq (fun z ↦ qh (z.symm free)) hb).2
    have v := G.cycSign ab aq (m.left.symm free)
    have w := G.cycSign (aq.symm free) m.left ab
    have x := G.reverse aq
    have y := G.reverse ah
    clear * - s u v w x y diff
    tauto
  have ad := m.sameEnd free blue a aq
  obtain ⟨K,ak,bk,_⟩ := mixedTriangle free blue a l ab
  exact diff (G.transfer m ab ad hd ah ak (bk.symm free))

include free finite in
theorem EmptyLink.propagate (n : A.EmptyLink b) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (ab : A.Adj B) (q : Q.EndAt (7 - b)) (m : Mid Q B D b) : False := by
  obtain ⟨G⟩ := diagram free A
  have r := (G.red _ _).mp ab
  obtain ⟨H,h,ah,e⟩ := G.bothSigns free finite blue a (rr r)
  exact n.propagateOpposite free blue a l ab h ah G
    (by unfold Diagram.arrow; unfold Red at r; omega) q m

/-- The direction b points from the centre to the leaf. -/
def Interpolates (B A C : Vertex M) (b : ℕ) :=
  ∀ x y, ¬ A.val x → ¬ C.val x → ¬ B.val y → ¬ C.val y →
    From M C.val (fun w ↦ M.L x w = b ∧ M.L w y = b)

include free in
theorem forcedInterpolation (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b)
    (ab : A.Adj B) (no : ∀ D, ¬ Mid A B D b) :
    ∃ C, Mid B A C (7 - b) ∧ Interpolates B A C (7 - b) ∧
      Accumulation M b A.val B.val C.val := by
  rcases blue with rfl|rfl
  · rcases lowCentreOrAccumulation free a l ab with ⟨D,_,n,o,h,c⟩|⟨C,⟨p,n,o,h,c⟩,acc⟩
    · change Centre M A.val B.val D at c
      exact (no ⟨D,c.right.limit⟩ ⟨c,h,n,o⟩).elim
    change Centre M B.val A.val C at c
    refine ⟨⟨C,c.right.limit⟩,⟨c,h,fun x u v ↦ n x v u,
      fun x y s t u v e ↦ o y x u v s t (flip M (.inr rfl) e)⟩,?_,acc⟩
    intro x y s t u v F
    obtain ⟨w,r,⟨i,j⟩,e⟩ := p y x u v s t F
    exact ⟨w,r,⟨flip M (.inl rfl) j,flip M (.inl rfl) i⟩,e⟩
  rcases highCentreOrAccumulation free l a (ab.symm free) with ⟨D,_,n,o,h,c⟩|⟨C,⟨p,n,o,h,c⟩,acc⟩
  · change Centre M A.val B.val D at c
    exact (no ⟨D,c.right.limit⟩ ⟨c,h,fun x u v ↦ n x v u,
      fun x y s t u v e ↦ o y x u v s t (flip M (.inr rfl) e)⟩).elim
  change Centre M B.val A.val C at c
  exact ⟨⟨C,c.right.limit⟩,⟨c,h,n,o⟩,p,acc⟩

include free in
/-- The two assignments to the ends force separate exceptional arrays,
without a finiteness hypothesis. -/
theorem sharedAccumulations (a : A.EndAt 4) (a' : A.EndAt 3)
    (l : B.EndAt 4) (l' : B.EndAt 3) (ab : A.Adj B) :
    ∃ b C D, Blue b ∧ Mid A B C (7 - b) ∧ Mid B A D (7 - b) ∧
      Interpolates A B C (7 - b) ∧ Interpolates B A D (7 - b) ∧
      Accumulation M b B.val A.val C.val ∧ Accumulation M b A.val B.val D.val := by
  obtain ⟨e,_,_,blue,_,_,u,v⟩ := sharedEnds free a a' l l' ab
  have ae : A.EndAt e := by rcases blue with rfl|rfl <;> assumption
  have be : B.EndAt e := by rcases blue with rfl|rfl <;> assumption
  have ax : A.EndAt (7-e) := by rcases blue with rfl|rfl <;> assumption
  have bx : B.EndAt (7-e) := by rcases blue with rfl|rfl <;> assumption
  obtain ⟨C,m,s,h⟩ := forcedInterpolation free (br blue) (by rwa [bd blue] :
    B.EndAt (7-(7-e))) ax (ab.symm free) v
  obtain ⟨D,n,t,k⟩ := forcedInterpolation free (br blue) (by rwa [bd blue] :
    A.EndAt (7-(7-e))) bx ab u
  exact ⟨7-e,C,D,br blue,m,n,s,t,h,k⟩

include free finite in
/-- The exception arrays occur on every mixed edge at B. -/
theorem EmptyLink.accumulations (n : A.EmptyLink b) (blue : Blue b) (a : A.EndAt (7 - b))
    (l : B.EndAt b) (ab : A.Adj B) (q : Q.EndAt (7 - b)) (qb : Q.Adj B) :
    ∃ C, Mid B Q C (7 - b) ∧ Interpolates B Q C (7 - b) ∧
      Accumulation M b Q.val B.val C.val :=
  forcedInterpolation free blue q l qb (fun _ ↦ n.propagate free finite blue a l ab q)

end RACatalog.S0N2.RA79.PageCover.Vertex
