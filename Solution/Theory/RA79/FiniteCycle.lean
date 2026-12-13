/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Mathlib.Data.Fintype.Pigeonhole
public import Solution.Theory.RA79.FiniteExits

/-! # Three ordinary colours cannot have cyclic blue directions -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffFinite

variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3}
  {i j r : Fin 3} (p : OffFinite M E k)

def Missing (M : code.Rep X) (E : Finset X) (k : X → Fin 3) (u : Bool) (i j : Fin 3) :=
  ∃ F : Finset X, E ⊆ F ∧ ∀ ⦃x y⦄, x ∉ F → y ∉ F → k x = i → k y = j → M.L x y ≠ flow u

include p in
theorem classInfinite [Nonempty X] (i : Fin 3) : Set.Infinite {x | x ∉ E ∧ k x = i} := by
  classical
  intro fin
  obtain ⟨j,t,h⟩ := (show ∀ i : Fin 3, ∃ j t, ∀ a, a ≠ i → a = j ∨ a = t by decide) i
  refine noCofiniteCover M (E ∪ fin.toFinset) ?_ (p.mono j) (p.mono t)
  intro x n
  have o : x ∉ E := fun m ↦ n (Finset.mem_union_left _ m)
  have ne : k x ≠ i := fun e ↦ n (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨o,e⟩))
  exact (h _ ne).imp (fun a ↦ ⟨o,a⟩) (fun a ↦ ⟨o,a⟩)

include p in
/-- If only one direction between each pair survives, a cyclic orientation
is impossible. Two equal-coloured points agree on every exception. Take two
neighbours of the same red sign at one, straddling the other in blue. -/
theorem noCycle [Nonempty X] (u : Bool) (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (a : Missing M E k u i j) (b : Missing M E k u j r) (c : Missing M E k u r i) :
    False := by
  classical
  obtain ⟨A,e,ab⟩ := a
  obtain ⟨B,_,bc⟩ := b
  obtain ⟨C,_,ca⟩ := c
  let F := A ∪ B ∪ C
  have sub : E ⊆ F := e.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  let T := {x | x ∉ F ∧ k x = i}
  have : Infinite T := Set.infinite_coe_iff.mpr ((p.enlarge sub).classInfinite i)
  let f (x : T) (v : F) : Fin 5 := ⟨M.L x.val v.val,M.lt _ _⟩
  obtain ⟨x,y,diff,same⟩ := Finite.exists_ne_map_eq_of_infinite f
  have n : x.val ≠ y.val := fun h ↦ diff (Subtype.ext h)
  have out (z : X) (xz : M.L x.val z = 1) (yz : M.L y.val z = 3 ∨ M.L y.val z = 4) :
      z ∉ F := by
    intro h
    have eq : M.L x.val z = M.L y.val z := congrArg Fin.val (congrFun same ⟨z,h⟩)
    omega
  obtain ⟨v,xv,yv⟩ := bracket M (.inl rfl) (blue (!u)) n
  obtain ⟨w,xw,yw⟩ := bracket M (.inl rfl) (blue u) n
  have ov := out v xv (yv.symm ▸ blue (!u))
  have ow := out w xw (yw.symm ▸ blue u)
  have vy : M.L v y.val = flow u := by simpa using back yv
  have nv := p (fun m ↦ x.property.1 (sub m)) (fun m ↦ ov (sub m)) (.inl xv)
  have nw := p (fun m ↦ x.property.1 (sub m)) (fun m ↦ ow (sub m)) (.inl xw)
  have vr : k v ≠ r := fun h ↦ ca (fun m ↦ ov (by simp [F,m]))
    (fun m ↦ y.property.1 (by simp [F,m])) h y.property.2 vy
  have wj : k w ≠ j := fun h ↦ ab (fun m ↦ y.property.1 (by simp [F,m]))
    (fun m ↦ ow (by simp [F,m])) y.property.2 h yw
  have := x.property.2
  exact bc (fun m ↦ ov (by simp [F,m])) (fun m ↦ ow (by simp [F,m])) (by omega) (by omega)
    (step M (blue u) vy yw (comparable M (.inl rfl) xv xw))

end RACatalog.S0N2.RA79.OffFinite
