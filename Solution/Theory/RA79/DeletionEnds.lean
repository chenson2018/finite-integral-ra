/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionOrder

/-!
# Infinite end components after deleting a block

Every end component contains a directed red path of length two avoiding
any given finite set. Every point of that component reaches the entire
complement of the deleted block using one fixed blue direction and
arbitrary red directions.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Deletion

variable {X : Type*} {M : code.Rep X} {A : X → Prop} {x y : X} {b : ℕ}

namespace EndComponent

theorem extend (h : x ∈ EndComponent M A b) (u : ¬ A y)
    (s : Red (M.L y x) ∨ M.L y x = b) : y ∈ EndComponent M A b :=
  ⟨u,fun z v ↦ Relation.ReflTransGen.trans (OutsidePath.step u h.1 s) (h.2 z v)⟩

theorem cross (k : Blue b) (h : x ∈ EndComponent M A b)
    (u : ¬ A y) (n : y ∉ EndComponent M A b) : M.L x y = b :=
  OutsidePath.strict k h.1 u fun p ↦
    n ⟨u,fun z v ↦ Relation.ReflTransGen.trans p (h.2 z v)⟩

private theorem notBlock (h : Block M A) (k : Blue b)
    (occ : (EndComponent M A b).Nonempty) :
    ¬ Block M (fun x ↦ x ∈ EndComponent M A b) := by
  intro w
  obtain ⟨x,hx⟩ := occ
  have confined {z} (m : z ∈ EndComponent M A b) :
      ∃ d, Red d ∧ ∀ y, M.L z y = d → A y := by
    obtain ⟨d,r,a⟩ := w z m
    exact ⟨d,r,fun y e ↦ by_contra fun v ↦
      a y (extend m v (.inl (reverseRed M (e.symm ▸ r)))) e⟩
  obtain ⟨d,r,m⟩ := confined hx
  have only {z} (a : z ∈ EndComponent M A b) : x = z := by
    obtain ⟨e,s,n⟩ := confined a
    exact confinedCentre M h r s m n
  obtain ⟨z,xz,_⟩ := extreme M r k x ∅
  have ne : z ≠ x := by
    rintro rfl
    rw [M.L_self] at xz
    unfold Red at r
    omega
  obtain ⟨y,_,xy⟩ := bracket M r (br k) ne
  have yx := flip M (br k) xy
  rw [bd k] at yx
  have v : ¬ A y := by
    intro p
    rcases confinedSupport M h r m p with t|t
    · exact hx.1 (t.symm ▸ p)
    · exact rb t (br k) xy
  have t := only (extend hx v (.inr yx))
  rw [← t,M.L_self] at xy
  unfold Blue at k
  omega

private theorem lowBlockPoint (k : Blue b) (F : Finset X)
    (occ : (EndComponent M A b).Nonempty)
    (sub : ∀ x ∈ EndComponent M A b, x ∈ F) :
    ∃ t, A t ∧ ∀ x ∈ F, Red (M.L x t) ∨ M.L x t = 7-b := by
  obtain ⟨x,m⟩ := occ
  obtain ⟨t,_,lo⟩ := extreme M (.inl rfl) (br k) x F
  refine ⟨t,?_,lo⟩
  by_contra v
  have ht : t ∈ EndComponent M A b := by
    apply extend m v
    rcases lo x (sub x m) with r|e
    · exact .inl (reverseRed M r)
    exact .inr ((flip M (br k) e).trans (bd k))
  have p := lo t (sub t ht)
  rw [M.L_self] at p
  unfold Red Blue at *
  omega

/-- A nonempty first or last component cannot be finite. -/
theorem infinite (h : Block M A) (k : Blue b)
    (occ : (EndComponent M A b).Nonempty) : (EndComponent M A b).Infinite := by
  classical
  intro fin
  have sub (t) (m : t ∈ EndComponent M A b) := fin.mem_toFinset.mpr m
  obtain ⟨t,v,lo⟩ := lowBlockPoint k fin.toFinset occ sub
  obtain ⟨s,w,p⟩ := lowBlockPoint k (insert t fin.toFinset) occ
    (fun z m ↦ Finset.mem_insert_of_mem (sub z m))
  have ne : s ≠ t := by
    intro eq
    have m := p t (by simp)
    rw [eq,M.L_self] at m
    unfold Red Blue at *
    omega
  obtain ⟨d,r,absent⟩ := h s w
  obtain ⟨z,sz,tz⟩ := bracket M r (br k) ne
  have zt := (flip M (br k) tz).trans (bd k)
  have oz : ¬ A z := fun m ↦ absent z m sz
  have nz : z ∉ EndComponent M A b := by
    intro m
    rcases lo z (sub z m) with f|f
    · exact rb f k zt
    · unfold Blue at k
      omega
  apply notBlock h k occ
  apply limitBlock M (f := pure t) id
  intro a m
  have q : Red (M.L a t) := by
    rcases lo a (sub a m) with f|f
    · exact f
    exact (tri k ((flip M (br k) f).trans (bd k)) (cross k m oz nz) zt).elim
  exact Filter.eventually_pure.mpr q

/-- No finite deletion turns an end component into a block. -/
theorem pathAway (h : Block M A) (k : Blue b)
    (occ : (EndComponent M A b).Nonempty) (F : Finset X) :
    ∃ x y z, x ∈ EndComponent M A b ∧ y ∈ EndComponent M A b ∧
      z ∈ EndComponent M A b ∧ x ∉ F ∧ y ∉ F ∧ z ∉ F ∧
      M.L x y = 1 ∧ M.L y z = 1 := by
  by_contra! n
  have fin : Set.Finite {x | x ∈ EndComponent M A b ∧ x ∉ F} := by
    apply finiteSide M F _ h
    rintro y ⟨hy,oy⟩
    by_cases e : ∃ x, x ∈ EndComponent M A b ∧ x ∉ F ∧ M.L x y = 1
    · obtain ⟨x,hx,ox,xy⟩ := e
      exact ⟨1,.inl rfl,fun z yz ↦ or_iff_not_imp_left.mpr fun oz ↦
        by_contra fun vz ↦ n x y z hx hy (extend hy vz (.inl (reverseRed M (.inl yz))))
          ox oy oz xy yz⟩
    exact ⟨2,.inr rfl,fun x yx ↦ or_iff_not_imp_left.mpr fun ox ↦
      by_contra fun vx ↦ e ⟨x,extend hy vx (.inl (reverseRed M (.inr yx))),ox,
        rev (.inr rfl) yx⟩⟩
  apply infinite h k occ
  exact (fin.union F.finite_toSet).subset fun x hx ↦ by
    by_cases p : x ∈ F
    · exact .inr p
    exact .inl ⟨hx,p⟩

end EndComponent

theorem catalogDeletion {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X)
    {A : X → Prop} (h : Block (sound.repOfNetwork sat) A) :
    ∃ b, Blue b ∧ (EndComponent (sound.repOfNetwork sat) A b).Infinite := by
  have : Nonempty X := ⟨root⟩
  obtain ⟨b,k,t⟩ := endExists h
  exact ⟨b,k,EndComponent.infinite h k t⟩

end RACatalog.S0N2.RA79
