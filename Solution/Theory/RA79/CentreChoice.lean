/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.AnchoredReturn
public import Solution.Theory.RA79.MiddleLow
import Solution.Theory.RA79.MiddleBounds

/-! # The choice of centre without a finite space of limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C : X → Prop}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

def JointReturn (M : code.Rep X) (A B C : X → Prop) :=
  ∀ F : Finset X, ∃ l h w, Return M F l h w ∧ ∀ x ∈ F,
    ((A x ↔ Red (M.L x l)) ∧ (B x ↔ Red (M.L x h))) ∧ (C x ↔ Red (M.L x w))

theorem IteratedReturn.low (r : IteratedReturn M 3 A B C) : JointReturn M A B C := by
  intro F
  obtain ⟨h,_,_,_,d,s⟩ := r F
  obtain ⟨l,w,_,e,u,v,g⟩ := d F
  exact ⟨l,h,w,⟨reverseRed M e,u,v,fun x m ↦ (g x m).2.1,fun x m ↦ (s x m).2.1⟩,
    fun x m ↦ ⟨⟨(g x m).1,(s x m).1⟩,(s x m).2.2.trans (g x m).2.2⟩⟩

theorem IteratedReturn.high (r : IteratedReturn M 4 A B C) : JointReturn M B A C := by
  intro F
  obtain ⟨l,_,_,_,d,s⟩ := r F
  obtain ⟨h,w,_,e,u,v,g⟩ := d F
  exact ⟨l,h,w,⟨e,flip M (.inr rfl) v,flip M (.inr rfl) u,fun x m ↦ (s x m).2.1,
    fun x m ↦ (g x m).2.1⟩,fun x m ↦
    ⟨⟨(s x m).1,(g x m).1⟩,(s x m).2.2.trans (g x m).2.2⟩⟩

namespace JointReturn

private theorem outside {F : Finset X} {l h w} (r : Return M F l h w) :
    l ∉ F ∧ w ∉ F := by
  constructor
  · intro m
    have t := r.low _ m
    rw [M.L_self] at t
    unfold Red at t
    omega
  intro m
  have t := r.low _ m
  rw [r.down] at t
  unfold Red at t
  omega

include free in
private theorem choose (r : JointReturn M A B C) (first : Bool)
    (miss : ¬ From M C (if first then B else A)) : Sampling M A B C first := by
  classical
  obtain ⟨E,t⟩ := not_forall.mp miss
  apply sampledOfSupply free first
  intro F
  obtain ⟨l,h,w,k,s⟩ := r (E ∪ F)
  have n : ¬ (if first then B else A) w := fun e ↦
    t ⟨w,fun m ↦ (outside k).2 (Finset.mem_union_left _ m),e,
      fun x m ↦ (s x (Finset.mem_union_left _ m)).2⟩
  exact ⟨l,h,w,smallerReturn k (Finset.subset_union_right),by cases first <;> exact n,
    fun x m ↦ s x (Finset.mem_union_right _ m)⟩

include free in
/-- When the end limits are adjacent, the middle must miss one
of them, so an end is the centre. -/
theorem centres (r : JointReturn M A B C) (b : Limit M B) (c : Limit M C)
    (ab : From M A B) :
    (Sampling M A B C true ∧ ¬ From M C B) ∨
    (Sampling M A B C false ∧ ¬ From M C A) := by
  classical
  by_cases cb : From M C B
  · have ca : ¬ From M C A := by
      intro ca
      obtain ⟨E,t⟩ := ab.limit.contactTest free b
      obtain ⟨F,u⟩ := c.contactTest free ab.limit
      obtain ⟨G,v⟩ := c.contactTest free b
      let T (l _ w : X) := B l ∧ A w ∧ B w
      let R (x l h w : X) := ((A x ↔ Red (M.L x l)) ∧ (B x ↔ Red (M.L x h))) ∧
        (C x ↔ Red (M.L x w))
      have supply (H : Finset X) : ∃ l h w, Return M H l h w ∧ T l h w ∧
          ∀ x ∈ H, R x l h w := by
        obtain ⟨l,h,w,k,s⟩ := r (E ∪ F ∪ G ∪ H)
        obtain ⟨o,p⟩ := outside k
        exact ⟨l,h,w,smallerReturn k Finset.subset_union_right,
          ⟨(t l (fun m ↦ o (by simp [m])) (fun x m ↦ (s x (by simp [m])).1.1)).mpr ab,
           (u w (fun m ↦ p (by simp [m])) (fun x m ↦ (s x (by simp [m])).2)).mpr ca,
           (v w (fun m ↦ p (by simp [m])) (fun x m ↦ (s x (by simp [m])).2)).mpr cb⟩,
          fun x m ↦ s x (by simp [m])⟩
      obtain ⟨p,d,g,s,_,e,sym,dt⟩ := returnPatterns M free T R supply ∅
      obtain ⟨bl,aw,bw⟩ := (g 0).2.1
      have red (i j) (h : Red (M.L (p i 0) (p j 1))) : Red (d i j).val := by
        rwa [← e i j 0 1 (by decide)]
      have h := red 0 1 ((s 0 1 (by decide) 0).1.2.mp bl)
      have l := (sym 2 0).mp (red 2 0 ((s 0 1 (by decide) 2).1.1.mp aw))
      have m := (sym 2 1).mp (red 2 1 ((s 0 1 (by decide) 2).1.2.mp bw))
      unfold TwoRedPairs at dt
      clear * - dt h l m
      tauto
    exact .inr ⟨r.choose free false ca,ca⟩
  exact .inl ⟨r.choose free true cb,cb⟩

end JointReturn
end RACatalog.S0N2.RA79.PageCover
