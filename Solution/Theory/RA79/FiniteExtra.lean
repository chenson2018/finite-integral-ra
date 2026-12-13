/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteExits

/-! # Adding an exceptional vertex to an exit block in 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffFinite.Cut

variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3} {i : Fin 3}
  {t x y : X} (c : Cut M E k) (proper : OffFinite M E k) (cuts : Cuts M E k)

include proper cuts in
/-- If the opposite side has no pure points, a vertex in the deleted set
with both a red contact and a blue exit to i joins the exit block for i. -/
theorem exitExtra (u : Bool) (empty : ∀ a b, ¬ c.profile (!u) a b)
    (ht : t ∈ E) (ox : x ∉ E) (hx : k x = i) (tx : Red (M.L t x))
    (oy : y ∉ E) (hy : k y = i) (ty : M.L t y = flow u) :
    Block M (fun z ↦ Exits M E k u i z ∨ z = t) := by
  classical
  apply blockOfTests
  intro F
  have pick (z) : ∃ v, Exits M E k u i z → v ∉ E ∧ k v = i ∧ M.L z v = flow u := by
    by_cases h : Exits M E k u i z
    · obtain ⟨v,hv⟩ := h.2.2
      exact ⟨v,fun _ ↦ hv⟩
    exact ⟨z,fun e ↦ (h e).elim⟩
  choose v edge using pick
  let T := insert x (insert y (F ∪ F.image v))
  obtain ⟨d,sub,inc⟩ := cutExists proper cuts (c.G ∪ T)
  have test {z} (m : z ∈ T) := sub (Finset.mem_union_right _ m)
  -- The new cut inherits the absence of opposite profiles.
  have none (a b) : ¬ d.profile (!u) a b := by
    rintro ⟨h,sh,kh,q⟩
    exact empty a b ⟨h,fun z m ↦ sh z (inc (Finset.mem_union_left _ m)),kh,
      fun z m ↦ q z (sub (Finset.mem_union_left _ (c.sub m)) (c.ordinary m))⟩
  -- The same sign at x forces the new pure vertex to be blue to t.
  have xt := reverseRed M tx
  obtain ⟨l,sl,xl⟩ := d.neighbour u x xt
  have tl := (sl t (d.mem ht)).resolve_left (comparable M xt rfl xl)
  have lt : M.L l t = flow u := by
    cases u
    · exact flip M (.inr rfl) tl
    · exact flip M (.inl rfl) tl
  obtain ⟨j,_,q⟩ := (d.kind sl).resolve_right fun ⟨_,a,h⟩ ↦ none a _ h
  have ji := ((q x (test (by simp [T]) ox)).mp (xl.symm ▸ xt)).symm.trans hx
  subst j
  obtain ⟨w,wl,eq⟩ := d.returnPoint proper sl q
  refine ⟨w,fun z fz h ↦ ?_⟩
  rcases h with ex | rfl
  · obtain ⟨ov,kv,zv⟩ := edge z ex
    have fv : v z ∈ T := by simp [T,Finset.mem_image_of_mem v fz]
    have vw := (eq _ (test fv ov)).mpr kv
    by_contra nr
    exact ex.1 ((eq z (test (by simp [T,fz]) ex.2.1)).mp (step M (blue u) zv vw nr))
  · have yw := (eq y (test (by simp [T]) oy)).mpr hy
    by_contra nr
    exact Deletion.tri (blue u) (step M (blue u) ty yw nr) wl lt

end RACatalog.S0N2.RA79.OffFinite.Cut
