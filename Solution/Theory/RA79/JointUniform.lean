/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointGaps
public import Mathlib.Order.PiLex

/-! # Uniformity of all three chains over the original representation -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalEdge
universe u v

/-- A colouring of the lexicographic power by its coordinate set
has a monochromatic copy of the alphabet. Otherwise at coordinate c
one can extend each prefix to exclude the colour c permanently. -/
theorem uniformLex {C : Type u} [LinearOrder C] [WellFoundedLT C]
    {I : Type v} [LinearOrder I] (f : Lex (C → I) → C) :
    ∃ g : I → Lex (C → I), StrictMono g ∧ ∀ i j, f (g i) = f (g j) := by
  classical
  by_contra fail
  have avoid (c : C) (p : ∀ t : C, t < c → I) :
      ∃ i : I, ∀ z : C → I, (∀ t h, z t = p t h) → z c = i → f (toLex z) ≠ c := by
    by_contra! bad
    choose z agree value same using bad
    refine fail ⟨fun i ↦ toLex (z i),?_,fun i j ↦ (same i).trans (same j).symm⟩
    intro i j ij
    exact ⟨c,fun t h ↦ (agree i t h).trans (agree j t h).symm,
      by change z i c < z j c; rwa [value,value]⟩
  choose next skips using avoid
  let z : C → I := wellFounded_lt.fix next
  let c := f (toLex z)
  exact skips c (fun t _ ↦ z t) z (fun _ _ ↦ rfl) (wellFounded_lt.fix_eq next c) rfl

/-- New points occur in triples indistinguishable by labels from any old
point, even with one chain entirely formed of points with infinitely many gaps. -/
theorem extendJointUniform {X : Type u} [Nonempty X] (M : code.Rep X)
    (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ FiniteCopies M R ∧
      ∃ (p x y : I → Y) (a b c d : ℕ), JointRoots R p x y a b c d ∧
        UniformOver R e p ∧ UniformOver R e x ∧ UniformOver R e y ∧
        ((∀ i, (Gaps R (p i)).Infinite) ∨ (∀ i, (Gaps R (x i)).Infinite) ∨
          (∀ i, (Gaps R (y i)).Infinite)) := by
  let C := X → ℕ × ℕ × ℕ
  let ord : LinearOrder C := IsWellOrder.linearOrder WellOrderingRel
  let wf : @WellFoundedLT C ord.toLT := IsWellOrder.wf (α := C) (r := WellOrderingRel)
  let J := I ×ₗ ℕ
  let jord : LinearOrder J := inferInstanceAs (LinearOrder (I ×ₗ ℕ))
  obtain ⟨Y,R,e,inj,old,copy,p,x,y,a,b,c,d,o,gaps⟩ := extendJointGaps M (Lex (C → J))
  let f (i : Lex (C → J)) : C := fun t ↦ (R.L (e t) (p i),R.L (e t) (x i),R.L (e t) (y i))
  obtain ⟨g,inc,same⟩ := uniformLex f
  let h (i : I) := g (toLex (i,0))
  have mono : StrictMono h := fun _ _ lt ↦ inc (Prod.Lex.left _ _ lt)
  have fresh (s : Lex (C → J) → Y) {k : ℕ} (bk : Blue k)
      (chain : ∀ i j : J, i < j → R.L (s (g i)) (s (g j)) = k)
      (eq : ∀ i j t, R.L (e t) (s (g i)) = R.L (e t) (s (g j))) :
      UniformOver R e (s ∘ h) := by
    intro t i
    refine ⟨?_,fun j ↦ eq _ _ t⟩
    intro w
    change s (g (toLex (i,0))) = e t at w
    have E := eq (toLex (i,0)) (toLex (i,1)) t
    rw [← w, R.L_self,chain (toLex (i,0)) (toLex (i,1)) (Prod.Lex.right i Nat.zero_lt_one)] at E
    unfold Blue at bk
    omega
  refine ⟨Y,R,e,inj,old,copy,p ∘ h,x ∘ h,y ∘ h,a,b,c,d,
    ⟨⟨o.red,o.blue,o.first,o.second,fun _ _ l ↦ o.chains _ _ (mono l),
      fun _ _ l ↦ o.early _ _ (mono.monotone l),fun _ _ l ↦ o.late _ _ (mono l)⟩,
      fun _ _ l ↦ o.order _ _ (mono l),fun _ _ ↦ o.anchors _ _⟩,
    fresh p (.inl rfl) (fun _ _ l ↦ o.order _ _ (inc l))
      (fun i j t ↦ congrArg Prod.fst (congrFun (same i j) t)),
    fresh x o.first (fun _ _ l ↦ (o.chains _ _ (inc l)).1)
      (fun i j t ↦ congrArg (fun a ↦ a.2.1) (congrFun (same i j) t)),
    fresh y o.second (fun _ _ l ↦ (o.chains _ _ (inc l)).2)
      (fun i j t ↦ congrArg (fun a ↦ a.2.2) (congrFun (same i j) t)),?_⟩
  exact gaps.imp (fun u i ↦ u (h i)) (Or.imp (fun u i ↦ u (h i)) (fun u i ↦ u (h i)))

end RACatalog.S0N2.RA79
