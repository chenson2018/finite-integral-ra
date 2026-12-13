/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EveryFour

/-! # Local and directed constraints on four colours after finite deletion -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion

def OffFour {X : Type*} (M : code.Rep X) (E : Finset X) (k : X → Fin 4) :=
  ∀ ⦃x y⦄, x ∉ E → y ∉ E → Red (M.L x y) → k x ≠ k y

namespace OffFour

variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 4}
  (p : OffFour M E k)

include p in
theorem enlarge {F : Finset X} (sub : E ⊆ F) : OffFour M F k :=
  fun _ _ o n ↦ p (fun m ↦ o (sub m)) (fun m ↦ n (sub m))

include p in
theorem independent (i : Fin 4) : Independent M (fun t ↦ t ∉ E ∧ k t = i) :=
  fun _ _ x y r ↦ p x.1 y.1 r (x.2.trans y.2.symm)

variable [Nonempty X]
include p

/-- If every vertex of colour i misses some other colour then all of
class i can be recoloured simultaneously, using only three colours. -/
theorem allThree (i : Fin 4) :
    ∃ x, x ∉ E ∧ k x = i ∧ ∀ j, j ≠ i → ∃ y, y ∉ E ∧ k y = j ∧ Red (M.L x y) := by
  classical
  by_contra! miss
  have pick (x) : ∃ j, j ≠ i ∧ (x ∉ E → k x = i →
      ∀ y, y ∉ E → k y = j → ¬ Red (M.L x y)) ∧ (k x ≠ i → j = k x) := by
    by_cases h : k x = i
    · by_cases o : x ∉ E
      · obtain ⟨j,n,b⟩ := miss x o h
        exact ⟨j,n,fun _ _ ↦ b,fun a ↦ (a h).elim⟩
      obtain ⟨j,n⟩ := (show ∀ i : Fin 4, ∃ j, j ≠ i by decide) i
      exact ⟨j,n,fun a ↦ (o a).elim,fun a ↦ (a h).elim⟩
    exact ⟨k x,h,fun _ a ↦ (h a).elim,fun _ ↦ rfl⟩
  choose f avoid ok stay using pick
  let g (x) : Fin 3 := ⟨if f x < i then (f x).val else (f x).val - 1,by split <;> omega⟩
  apply noOffFinite M E g
  intro x y ox oy r e
  have eq : f x = f y := by
    have := avoid x
    have := avoid y
    have a := congrArg Fin.val e
    simp only [g] at a
    split_ifs at a <;> omega
  have n := p ox oy r
  by_cases a : k x = i
  · exact ok x ox a y oy ((stay y (by omega)).symm.trans eq.symm) r
  by_cases b : k y = i
  · exact ok y oy b x ox ((stay x a).symm.trans eq) (reverseRed M r)
  exact n ((stay x a).symm.trans (eq.trans (stay y b)))

/-- The same centre sees every other colour, and in either red direction
its neighbours occupy at least two colours. -/
theorem star (F : Finset X) (i : Fin 4) :
    ∃ x, x ∉ E ∧ x ∉ F ∧ k x = i ∧
      (∀ j, j ≠ i → ∃ y, y ∉ E ∧ y ∉ F ∧ k y = j ∧ Red (M.L x y)) ∧
      ∀ d, Red d → ∀ j, ∃ y, y ∉ E ∧ y ∉ F ∧ k y ≠ j ∧ M.L x y = d := by
  classical
  let D := E ∪ F
  have q := p.enlarge (show E ⊆ D from Finset.subset_union_left)
  have small (j : Fin 4) : Set.Finite {x | ∃ d, Red d ∧
      ∀ y, M.L x y = d → y ∈ D ∨ y ∉ D ∧ k y = j} :=
    finiteSide M D (fun _ s ↦ s) (fun x h ↦
      ⟨1,.inl rfl,fun y m e ↦ q.independent j x y h m (.inl e)⟩)
  let S := Finset.univ.biUnion fun j ↦ (small j).toFinset
  obtain ⟨x,o,a,h⟩ := (q.enlarge (show D ⊆ D ∪ S from Finset.subset_union_left)).allThree i
  have out {z} (e : z ∉ D ∪ S) : z ∉ E ∧ z ∉ F := by
    have m : z ∉ D := fun h ↦ e (Finset.mem_union_left _ h)
    simpa [D] using m
  refine ⟨x,(out o).1,(out o).2,a,fun j n ↦ ?_,fun d rd j ↦ ?_⟩
  · obtain ⟨y,m,b,r⟩ := h j n
    exact ⟨y,(out m).1,(out m).2,b,r⟩
  by_contra! no
  apply o
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
    (small j).mem_toFinset.mpr ⟨d,rd,fun y e ↦ ?_⟩⟩)
  by_cases m : y ∈ D
  · exact .inl m
  have z : y ∉ E ∧ y ∉ F := by simpa [D] using m
  exact .inr ⟨m,of_not_not fun n ↦ no y z.1 z.2 n e⟩

def Often (M : code.Rep X) (k : X → Fin 4) (i j : Fin 4) :=
  ∀ F : Finset X, ∃ x y, x ∉ F ∧ y ∉ F ∧ k x = i ∧ k y = j ∧ M.L x y = 1

/-- A single hub colour works beyond every finite deletion and in both
orientations. The endpoints can vary with the target and orientation. -/
theorem hub : ∃ c, ∀ i, i ≠ c → Often M k c i ∧ Often M k i c := by
  classical
  let D (i j) := i ≠ j ∧ ¬ Often M k i j
  have gap (i j) (a : D i j) : ∃ F : Finset X, ∀ x y, x ∉ F → y ∉ F →
      k x = i → k y = j → M.L x y ≠ 1 := by
    have bad := a.2
    unfold Often at bad
    push Not at bad
    exact bad
  have fourth : ∀ i j t : Fin 4, i ≠ j → i ≠ t → j ≠ t →
      ∃ s, ∀ a, a ≠ i → a ≠ s → a = j ∨ a = t := by decide
  have left (i j t) (a : D i j) (b : D i t) : j = t := by
    by_contra n
    obtain ⟨s,rule⟩ := fourth i j t a.1 b.1 n
    obtain ⟨F,f⟩ := gap _ _ a
    obtain ⟨G,g⟩ := gap _ _ b
    obtain ⟨x,o,m,hx,_,h⟩ := p.star (F ∪ G) i
    obtain ⟨y,u,v,ns,e⟩ := h 1 (.inl rfl) s
    rcases rule (k y) (fun w ↦ p o u (.inl e) (hx.trans w.symm)) ns with l|l
    · exact f x y (fun z ↦ m (Finset.mem_union_left _ z))
        (fun z ↦ v (Finset.mem_union_left _ z)) hx l e
    exact g x y (fun z ↦ m (Finset.mem_union_right _ z))
      (fun z ↦ v (Finset.mem_union_right _ z)) hx l e
  have right (i j t) (a : D i j) (b : D t j) : i = t := by
    by_contra n
    obtain ⟨s,rule⟩ := fourth j i t a.1.symm b.1.symm n
    obtain ⟨F,f⟩ := gap _ _ a
    obtain ⟨G,g⟩ := gap _ _ b
    obtain ⟨x,o,m,hx,_,h⟩ := p.star (F ∪ G) j
    obtain ⟨y,u,v,ns,e⟩ := h 2 (.inr rfl) s
    have yx : M.L y x = 1 := rev (.inr rfl) e
    rcases rule (k y) (fun w ↦ p o u (.inr e) (hx.trans w.symm)) ns with l|l
    · exact f y x (fun z ↦ v (Finset.mem_union_left _ z))
        (fun z ↦ m (Finset.mem_union_left _ z)) l hx yx
    exact g y x (fun z ↦ v (Finset.mem_union_right _ z))
      (fun z ↦ m (Finset.mem_union_right _ z)) l hx yx
  have meet (i j s t) (a : D i j) (b : D s t) : i = s ∨ i = t ∨ j = s ∨ j = t := by
    by_contra! n
    obtain ⟨F,f⟩ := gap _ _ a
    obtain ⟨G,g⟩ := gap _ _ b
    let H := E ∪ (F ∪ G)
    have q := p.enlarge (show E ⊆ H from Finset.subset_union_left)
    have all : ∀ i j s t : Fin 4, i ≠ j → s ≠ t → i ≠ s → i ≠ t → j ≠ s → j ≠ t →
        ∀ v, v = i ∨ v = j ∨ v = s ∨ v = t := by decide
    refine noPairing M H ?_ (q.independent i) (q.independent j)
      (q.independent s) (q.independent t) (.inl rfl) (.inl rfl) ?_ ?_
    · intro x o
      simp only [o,not_false_eq_true,true_and]
      exact all i j s t a.1 b.1 n.1 n.2.1 n.2.2.1 n.2.2.2 (k x)
    · exact fun x y hx hy ↦ f x y (fun z ↦ hx.1 (by simp [H,z]))
        (fun z ↦ hy.1 (by simp [H,z])) hx.2 hy.2
    · exact fun x y hx hy ↦ g x y (fun z ↦ hx.1 (by simp [H,z]))
        (fun z ↦ hy.1 (by simp [H,z])) hx.2 hy.2
  obtain ⟨c,h⟩ := completeIndex D left right meet
  exact ⟨c,fun i n ↦ ⟨of_not_not fun e ↦ (h i).1 ⟨n.symm,e⟩,
    of_not_not fun e ↦ (h i).2 ⟨n,e⟩⟩⟩

end OffFour
end RACatalog.S0N2.RA79
