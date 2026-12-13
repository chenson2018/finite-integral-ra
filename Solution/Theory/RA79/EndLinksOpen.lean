/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndSetup

/-! # The opposite-end neighbours of a limit form a complete bipartite graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop} {b : ℕ}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : EndSetup M)

private theorem externalPair {P : X → Prop} (a : Limit M A) (test : Forces M A P) :
    ∃ x p q, P x ∧ ¬ A p ∧ ¬ A q ∧ M.L x p = 1 ∧ M.L x q = 2 := by
  classical
  let bad (x : X) := ∃ d, Red d ∧ ∀ y, M.L x y = d → y ∈ (∅ : Finset X) ∨ A y
  have f : Set.Finite {x | bad x} := finiteSide M ∅ (fun _ h ↦ h) a.allFrom.block
  obtain ⟨x,o,h,_⟩ := test.fromLimit a f.toFinset
  have pick (d) (r : Red d) : ∃ y, ¬ A y ∧ M.L x y = d := by
    by_contra! fail
    exact o (f.mem_toFinset.mpr ⟨d,r,fun y e ↦ .inr (by_contra fun n ↦ fail y n e)⟩)
  obtain ⟨p,u,e⟩ := pick 1 (.inl rfl)
  obtain ⟨q,v,g⟩ := pick 2 (.inr rfl)
  exact ⟨x,p,q,h,u,v,e,g⟩

include free fin in
private theorem orderedCentre (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b))
    (d : EndLimit M D b) (adj : From M A D) :
    ∃ C, Centre M A D C ∧ ∀ u y, ¬ D u → ¬ C u → ¬ A y → ¬ C y → M.L y u ≠ b := by
  rcases blue with rfl|rfl
  · obtain ⟨C,_,_,o,_,c⟩ := fin.sample a d adj true
    exact ⟨C,c,o⟩
  obtain ⟨C,_,_,o,_,c⟩ := fin.sample d a ((contact free a.limit d.limit).mp adj) false
  exact ⟨C,c,fun u y p q r s e ↦ o y u r s p q (flip M (.inr rfl) e)⟩

private def LinkTest (M : code.Rep X) (A : X → Prop) (b : ℕ) (x : X) :=
  (∀ D, EndLimit M D b → (D x ↔ From M A D)) ∧
  ∀ D, EndLimit M D b → From M A D →
    ∃ C, Centre M A D C ∧ C x ∧
      ∀ u y, ¬ D u → ¬ C u → ¬ A y → ¬ C y → M.L y u ≠ b

include free fin in
/-- Observe one chosen middle support per adjacent opposite end. -/
private theorem linkTest (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b)) :
    Forces M A (LinkTest M A b) := by
  classical
  let S := {J : Vertex M | J.EndAt b ∧ From M A J.val}
  have small : S.Finite := (fin.finite _ blue).subset fun _ h ↦ h.1
  let := small.fintype
  choose C c o using fun j : ↥S ↦ orderedCentre free fin blue a j.property.1 j.property.2
  let middle : ↥S → Vertex M := fun j ↦ ⟨C j,(c j).right.limit⟩
  obtain ⟨F,f⟩ := Vertex.observe free ((fin.finite _ blue).union (Set.finite_range middle))
    ⟨A,a.limit⟩
  refine ⟨F,fun x n e ↦ ?_⟩
  have h := f x n e
  refine ⟨fun D d ↦ h ⟨D,d.limit⟩ (.inl d),fun D d ad ↦ ?_⟩
  let j : ↥S := ⟨⟨D,d.limit⟩,d,ad⟩
  exact ⟨C j,c j,(h (middle j) (.inr ⟨j,rfl⟩)).mpr (c j).adjacent,o j⟩

private theorem excludes {x p q : X} {d : ℕ} (a : Block M A) (h : A x)
    (r : Red d) (e : M.L x p = d) (g : M.L x q = 3 - d) (u : A p) : ¬ A q := by
  intro v
  obtain ⟨t,rt,n⟩ := a _ h
  have l := n _ u
  have k := n _ v
  unfold Red at r rt
  omega

/-- If D misses the external neighbour q, its middle support must
contain q. A sufficiently extreme h of the opposite sign then belongs
to D by the comparison of the two exclusive parts. -/
private theorem acrossEnds {x p q h : X} {t : ℕ}
    (d : EndLimit M D b) (dx : D x) (cx : LinkTest M A b x)
    (ap : ¬ A p) (aq : ¬ A q) (r : Red t) (e : M.L x p = t) (g : M.L x q = 3 - t)
    (dq : ¬ D q) (u : M.L x h = t) (v : Red (M.L p h) ∨ M.L p h = b) : D h := by
  obtain ⟨C,c,k,o⟩ := cx.2 D d ((cx.1 _ d).mp dx)
  have cq := ((c.cover q).resolve_left aq).resolve_left dq
  have cp := mt (excludes c.right.block k r e g) (not_not.mpr cq)
  have ch := mt (excludes c.right.block k r u g) (not_not.mpr cq)
  exact by_contra fun n ↦ o h p n ch ap cp (v.resolve_left (comparable M r e u))

private theorem endSplit {x p q : X}
    (cx : LinkTest M A b x) (ap : ¬ A p) (aq : ¬ A q) (e : M.L x p = 1) (g : M.L x q = 2)
    (d : EndLimit M D b) (ad : From M A D) : D p ↔ ¬ D q := by
  obtain ⟨C,c,k,_⟩ := cx.2 D d ad
  refine ⟨excludes c.left.block ((cx.1 _ d).mpr ad) (.inl rfl) e g,fun nq ↦ ?_⟩
  by_contra np
  exact excludes c.right.block k (.inl rfl) e g
    (((c.cover p).resolve_left ap).resolve_left np) (((c.cover q).resolve_left aq).resolve_left nq)

include free in
private theorem endLinkAt {x p q : X}
    (cx : LinkTest M A b x) (ap : ¬ A p) (aq : ¬ A q)
    (e : M.L x p = 1) (g : M.L x q = 2) (l : EndLimit M B b) (ab : From M A B)
    (d : EndLimit M D b) (ad : From M A D) : From M B D ↔ (B p ↔ ¬ D p) := by
  classical
  obtain ⟨F,f⟩ := l.limit.contactTest free d.limit
  obtain ⟨h,o,s⟩ := l (F ∪ {x,p,q})
  have ch : D h ↔ From M B D := f h (fun m ↦ o (Finset.mem_union_left _ m))
    (fun t m ↦ (s t (Finset.mem_union_left _ m)).1)
  have r := (s x (by simp)).1.mp ((cx.1 B l).mpr ab)
  have dx := (cx.1 D d).mpr ad
  rw [← ch]
  have bp := endSplit cx ap aq e g l ab
  have dp := endSplit cx ap aq e g d ad
  rcases r with u|u
  · have n : ¬ B p := mt (s p (by simp)).1.mp (comparable M (.inl rfl) e u)
    have hd : D h ↔ ¬ D q :=
      ⟨excludes d.limit.allFrom.block dx (.inl rfl) u g,
        fun z ↦ acrossEnds d dx cx ap aq (.inl rfl) e g z u (s p (by simp)).2⟩
    tauto
  have n : ¬ B q := mt (s q (by simp)).1.mp (comparable M (.inr rfl) g u)
  have hd : D h ↔ ¬ D p :=
    ⟨excludes d.limit.allFrom.block dx (.inr rfl) u e,
      fun z ↦ acrossEnds d dx cx aq ap (.inr rfl) g e z u (s q (by simp)).2⟩
  tauto

include free fin in
/-- Colour the opposite-end neighbours of A by membership of one fixed
point p. Both colours occur. Two such neighbours are adjacent exactly
when their colours differ. -/
theorem EndSetup.bipartiteLink (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b)) :
    ∃ p, (∃ B, EndLimit M B b ∧ From M A B ∧ B p) ∧
      (∃ D, EndLimit M D b ∧ From M A D ∧ ¬ D p) ∧
      ∀ B D, EndLimit M B b → From M A B → EndLimit M D b → From M A D →
        (From M B D ↔ (B p ↔ ¬ D p)) := by
  obtain ⟨x,p,q,cx,ap,aq,e,g⟩ := externalPair a.limit (linkTest free fin blue a)
  obtain ⟨B,l,bx,nq⟩ := privateEnd (M := M) (x := x) (y := q) (.inr g) blue
  obtain ⟨D,d,dx,np⟩ := privateEnd (M := M) (x := x) (y := p) (.inl e) blue
  have ab := (cx.1 B l).mp bx
  exact ⟨p,⟨B,l,ab,(endSplit cx ap aq e g l ab).mpr nq⟩,
    ⟨D,d,(cx.1 D d).mp dx,np⟩,fun _ _ ↦ endLinkAt free cx ap aq e g⟩

include free fin in
/-- An edge joining opposite ends always lies in a triangle, with the
third vertex at the same end as B. -/
theorem EndSetup.linkTriangle (blue : b = 3 ∨ b = 4) (a : EndLimit M A (7 - b))
    (l : EndLimit M B b) (ab : From M A B) :
    ∃ D, EndLimit M D b ∧ From M A D ∧ From M B D := by
  obtain ⟨p,⟨D,d,ad,u⟩,⟨C,c,ac,v⟩,adj⟩ := EndSetup.bipartiteLink free fin blue a
  by_cases h : B p
  · exact ⟨_,c,ac,(adj B C l ab c ac).mpr (iff_of_true h v)⟩
  exact ⟨_,d,ad,(adj B D l ab d ad).mpr (iff_of_false h (not_not.mpr u))⟩

end RACatalog.S0N2.RA79.PageCover
