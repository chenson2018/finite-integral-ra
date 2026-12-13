/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteColours
import Solution.Theory.RA79.Aligned

/-! # The two-colour return argument after arbitrary finite deletions -/

@[expose] public section
namespace RACatalog.S0N2.RA79

variable {X : Type*} {M : code.Rep X}

/-- The three red neighbourhoods of a return over a large test cannot
all be independent on that test, even after a prescribed finite deletion. -/
theorem returnEdgeTest [Nonempty X] (M : code.Rep X) (E : Finset X) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w →
      ∃ x ∈ F, ∃ y ∈ F, x ∉ E ∧ y ∉ E ∧ Red (M.L x y) ∧
        ∃ z, (z = l ∨ z = h ∨ z = w) ∧ Red (M.L x z) ∧ Red (M.L y z) := by
  classical
  by_contra! no
  choose l h w ret avoid using no
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  obtain ⟨A,t,_,n⟩ := matchingClass M P
  apply n E
  intro x y ax ay ox oy r
  obtain ⟨G,s,m⟩ := hit {x,y}
  have a := s (Finset.mem_insert_self _ _)
  have b := s (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have bad := avoid G x a y b ox oy r
  have p := m x (by simp)
  have q := m y (by simp)
  have same (c : ℕ) (bc : c = 3 ∨ c = 4)
      (u : P.f x = c) (v : P.f y = c) : False := by
    rcases bc with rfl|rfl
    · exact bad _ (.inl rfl) (((ret G).sides a).1 (p.trans u)) (((ret G).sides b).1 (q.trans v))
    · exact bad _ (.inr (.inl rfl)) (((ret G).sides a).2 (p.trans u))
        (((ret G).sides b).2 (q.trans v))
  rcases t with rfl|rfl|rfl
  · exact same _ P.blue (P.fl _ ax) (P.fl _ ay)
  · exact same _ (Deletion.br P.blue) (P.fh _ ax) (P.fh _ ay)
  exact bad _ (.inr (.inr rfl)) (p.symm ▸ P.fw _ ax) (q.symm ▸ P.fw _ ay)

namespace OffFinite
variable {E : Finset X} {k : X → Fin 3} (p : OffFinite M E k)

/-- On a sufficiently large sample, no return has three different colours. -/
def Two (M : code.Rep X) (E : Finset X) (k : X → Fin 3) :=
  ∃ B : Finset X, E ⊆ B ∧ ∀ l h w, Return M B l h w → k w = k h ∨ k w = k l

include p in
private theorem allColours [Nonempty X] (i : Fin 3) : ∃ x, x ∉ E ∧ k x = i := by
  obtain ⟨F,s,g⟩ := p.signs
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨z,_,hz⟩ := extreme M (.inl rfl) (.inl rfl) x F
  have oz := extreme_ne (E := F) Finset.Subset.rfl (.inl rfl) hz
  by_cases a : k z = i
  · exact ⟨z,fun m ↦ oz (s m),a⟩
  obtain ⟨u,o,t,_⟩ := g oz i a 1 (.inl rfl)
  exact ⟨u,o,t⟩

private theorem colourTest {D : Finset X}
    (s : ∀ ⦃x⦄, x ∉ D → Signed M E k x) (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z i, (∀ y ∈ G, y ∉ E → k y = i → Red (M.L y z)) →
      ∀ x ∈ F, x ∉ D → Red (M.L x z) → k x = i := by
  classical
  have pick (x : X) (i : Fin 3) :
      ∃ u v, x ∉ D → k x ≠ i → u ∉ E ∧ v ∉ E ∧ k u = i ∧ k v = i ∧
        M.L x u = 1 ∧ M.L x v = 2 := by
    by_cases m : x ∉ D ∧ k x ≠ i
    · obtain ⟨u,ou,cu,xu⟩ := s m.1 i m.2 1 (.inl rfl)
      obtain ⟨v,ov,cv,xv⟩ := s m.1 i m.2 2 (.inr rfl)
      exact ⟨u,v,fun _ _ ↦ ⟨ou,ov,cu,cv,xu,xv⟩⟩
    exact ⟨x,x,fun o n ↦ (m ⟨o,n⟩).elim⟩
  choose u v h using pick
  let G (x) := Finset.univ.image (u x) ∪ Finset.univ.image (v x)
  refine ⟨F ∪ F.biUnion G,Finset.subset_union_left,fun z i all x fx ox r ↦ ?_⟩
  by_contra ne
  obtain ⟨ou,ov,cu,cv,xu,xv⟩ := h x i ox ne
  have inc {y} (gy : y ∈ G x) : y ∈ F ∪ F.biUnion G :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,fx,gy⟩)
  rcases r with a | a
  · exact comparable M (.inl rfl) xu a
      (all _ (inc (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) ou cu)
  · exact comparable M (.inr rfl) xv a
      (all _ (inc (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) ov cv)


private theorem covers {l h w : X} {G : Finset X} (r : Return M G l h w)
    {x} (hx : x ∈ G) (nr : ¬ Red (M.L x w)) :
    Red (M.L x l) ∨ Red (M.L x h) := by
  have nz : M.L x w ≠ 0 := fun e ↦ (return_ne (E := G) Finset.Subset.rfl r).2.2
    ((M.eq_zero_iff _ _).mp e ▸ hx)
  have lt : M.L x w < 5 := M.lt x w
  unfold Red at nr
  exact (show M.L x w = 3 ∨ M.L x w = 4 by omega).imp (r.sides hx).1 (r.sides hx).2

include p in
/-- The extreme of the middle colour must see both other colours. If it
misses one then the middle covers that entire colour. Each of the three
neighbourhoods would then be monochromatic on the smaller test. -/
theorem cutsOfTwo [Nonempty X] (two : Two M E k) :
    ∃ D : Finset X, E ⊆ D ∧ OffFinite M D k ∧ Cuts M D k := by
  classical
  obtain ⟨D,ed,s⟩ := p.signs
  have q := p.enlarge ed
  obtain ⟨H,dh,u⟩ := q.signs
  obtain ⟨A,edge⟩ := returnEdgeTest M H
  obtain ⟨B,_,pair⟩ := two
  obtain ⟨V,av,wh⟩ := colourTest u A
  choose point out col using q.allColours
  refine ⟨D,ed,q,fun T ↦ ?_⟩
  let U := T ∪ V ∪ Finset.univ.image point
  let F := U \ D
  obtain ⟨S,us,test⟩ := colourTest s U
  let G := D ∪ S ∪ B
  have dg : D ⊆ G := Finset.subset_union_left.trans Finset.subset_union_left
  have sg : S ⊆ G := Finset.subset_union_right.trans Finset.subset_union_left
  have vu : V ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have tu : T ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have ag : A ⊆ G := av.trans (vu.trans (us.trans sg))
  have mem {x} (m : x ∈ U) (o : x ∉ D) : x ∈ F := Finset.mem_sdiff.mpr ⟨m,o⟩
  have ordinary {x} (m : x ∈ F) : x ∉ D := (Finset.mem_sdiff.mp m).2
  have fs : F ⊆ S := (Finset.sdiff_subset).trans us
  refine ⟨F,G,fun _ t ↦ mem (tu t),tu.trans (us.trans sg),fun _ ↦ ordinary,dg,
    fs.trans sg,fun i ↦ ⟨point i,mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (out i),col i⟩,fun l h w r ↦ ?_⟩
  have restrict {C} (sub : C ⊆ G) : Return M C l h w :=
    ⟨r.edge,r.up,r.down,fun _ m ↦ r.low _ (sub m),fun _ m ↦ r.high _ (sub m)⟩
  have eg := ed.trans dg
  obtain ⟨ol,oh,ow⟩ := return_ne eg r
  have split (a b : X) (oa : a ∉ E) (eq : k w = k a)
      (cover : ∀ x ∈ S, ¬ Red (M.L x w) → Red (M.L x a) ∨ Red (M.L x b))
      (roles : ∀ z, z = l ∨ z = h ∨ z = w → z = a ∨ z = b ∨ z = w) :
      Mixed M k F a ∧ Pure M k F b (k a) := by
    have all (x) (dx : x ∈ S) (ox : x ∉ E) (v : k x = k a) : Red (M.L x b) :=
      (cover x dx (fun t ↦ p ox ow t (v.trans eq.symm))).resolve_left
        (fun t ↦ p ox oa t v)
    have pureB : Pure M k F b (k a) := by
      intro x fx
      exact ⟨test b (k a) all x (Finset.mem_sdiff.mp fx).1 (ordinary fx),
        all x (fs fx) (fun m ↦ ordinary fx (ed m))⟩
    refine ⟨fun i ne ↦ ?_,pureB⟩
    by_contra! missing
    have wall (x) (vx : x ∈ V) (o : x ∉ D) (hx : k x = i) : Red (M.L x w) := by
      have m := mem (vu vx) o
      by_contra n
      exact ne (hx.symm.trans ((pureB x m).mp
        ((cover x (fs m) n).resolve_left (missing x m hx))))
    obtain ⟨x,m,y,n,ox,oy,rxy,z,t,xz,yz⟩ := edge l h w (restrict ag)
    have fx := mem (vu (av m)) (fun h ↦ ox (dh h))
    have fy := mem (vu (av n)) (fun h ↦ oy (dh h))
    apply q (ordinary fx) (ordinary fy) rxy
    rcases roles z t with rfl|rfl|rfl
    · have hx := p (fun t ↦ ordinary fx (ed t)) oa xz
      have hy := p (fun t ↦ ordinary fy (ed t)) oa yz
      have nx : k x ≠ i := fun h ↦ missing _ fx h xz
      have ny : k y ≠ i := fun h ↦ missing _ fy h yz
      omega
    · exact ((pureB x fx).mp xz).trans ((pureB y fy).mp yz).symm
    exact (wh z i wall x m ox xz).trans (wh z i wall y n oy yz).symm
  rcases pair l h w (restrict Finset.subset_union_right) with eq|eq
  · exact .inl ⟨eq,split h l oh eq (fun _ t n ↦ (covers r (sg t) n).symm)
      (fun _ h ↦ by tauto)⟩
  exact .inr ⟨eq,split l h ol eq (fun _ t n ↦ covers r (sg t) n) (fun _ h ↦ h)⟩

end OffFinite
end RACatalog.S0N2.RA79
