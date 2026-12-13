/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActiveEdge

/-! # Combining a singleton class with the opposite side -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)


variable {A B : X → Prop} (pair : Paired M L H W b A B)

include k cov cut ind apart disj wy hz lx pair

omit lx in
theorem Paired.seed :
    ∃ u j d, L u ∧ ¬ B u ∧ H j ∧ ¬ A j ∧ M.L u j = d ∧ Red d ∧
      ∀ v, L v → ¬ B v → Single M L W (7-b) d v := by
  classical
  obtain ⟨j,h,n⟩ := pair.a.nonempty k cov cut ind disj wy hz
  obtain ⟨p,m,bad,r⟩ := pair.a.late h n ∅
  have rep := pair.a.core j h n
  have ret := (upperIff k cov cut ind apart disj wy hz m.1 h r).mp rep
  obtain ⟨q,g,pq,f⟩ := turnSign k cov cut ind apart disj wy hz m.1 r ret bad {j} ∅
  have pick : ∃ u, L u ∧ ¬ B u ∧ Red (M.L u j) := by
    by_cases bp : B p
    · have nq : ¬ B q := fun bq ↦ BlockPath pair.c.block r
        ((rev (rr r) pq).trans (rd r)) rfl bq bp (pair.cover j h n)
      exact ⟨q,g.1,nq,(f j (by simp) h rfl).symm ▸ rr r⟩
    exact ⟨p,m.1,bp,r⟩
  obtain ⟨u,l,o,e⟩ := pick
  have t := (upperIff k cov cut ind apart disj wy hz l h e).mp rep
  refine ⟨u,j,_,l,o,h,n,rfl,e,fun v lv nv ↦ ⟨lv,pair.c.core v lv nv,?_,?_⟩⟩
  · have a : M.L u j ∈ LowSigns M L W (7-b) v := by
      rw [← pair.c.signs u v l o lv nv]
      exact ⟨e,by rwa [bd k]⟩
    exact a.2
  rw [bd k]
  exact fun y ↦ nv (pair.inside v lv y)

theorem Paired.contacts :
    ∃ d, Red d ∧ ∀ v, L v → ¬ B v → Single M L W (7-b) d v ∧
      ∃ i, H i ∧ Both M H W (7-b) i ∧ B i ∧ M.L v i = d := by
  classical
  obtain ⟨u,j,d,l,o,h,n,uj,r,all⟩ := pair.seed k cov cut ind apart disj wy hz
  refine ⟨d,r,fun v lv nv ↦ ⟨all v lv nv,?_⟩⟩
  obtain ⟨i,m,ui,f⟩ := pair.c.sample u l o d r {v} ∅
  have t := pair.target k cov cut ind apart disj wy hz lx r (all u l o) h
    (pair.upper A pair.a j h n) (pair.cover j h n) uj m.1 ui
  exact ⟨i,m.1,t,pair.contains k cov cut ind apart disj wy hz lx m.1 t,f v (by simp) lv nv⟩

theorem Paired.block : Block M (fun x ↦ (L x ∧ ¬ B x) ∨ (H x ∧ ¬ Both M H W (7-b) x)) := by
  classical
  obtain ⟨d,r,hit⟩ := pair.contacts k cov cut ind apart disj wy hz lx
  have miss (u v) (a : L u ∧ ¬ B u) (f : H v ∧ ¬ Both M H W (7-b) v) (e : M.L u v = d) :
      False := by
    obtain ⟨g,j,h,t,c,uj⟩ := hit u a.1 a.2
    exact f.2 (pair.target k cov cut ind apart disj wy hz lx r g h t c uj f.1 e)
  have put (v) (f : H v ∧ ¬ Both M H W (7-b) v) : A v :=
    by_contra fun o ↦ f.2 (pair.upper A pair.a v f.1 o)
  intro v m
  rcases m with a|f
  · refine ⟨d,r,fun u g e ↦ ?_⟩
    rcases g with b|b
    · exact pair.c.free v u a b (e.symm ▸ r)
    exact miss v u a b e
  by_cases some : ∃ u, L u ∧ ¬ B u ∧ M.L v u = d
  · obtain ⟨u,l,n,vu⟩ := some
    obtain ⟨a,j,h,t,c,uj⟩ := hit u l n
    refine ⟨3-d,rr r,fun w g e ↦ ?_⟩
    have wv := (rev (rr r) e).trans (rd r)
    rcases g with m|m
    · exact miss w v m f wv
    exact pair.noPath k cov cut ind apart disj wy hz lx r a h t c uj m.1 m.2 f.1 wv vu
  obtain ⟨s,rs,no⟩ := pair.a.block v (put v f)
  refine ⟨s,rs,fun u m e ↦ ?_⟩
  rcases m with a|a
  · have : M.L v u ≠ d := fun eq ↦ some ⟨u,a.1,a.2,eq⟩
    exact miss u v a f (by have := rev rs e; unfold Red at r rs; omega)
  exact no u (put u a) e

theorem Paired.five : Colourable M 5 := by
  obtain ⟨f,diff⟩ := palette M pair.c.block (pair.block k cov cut ind apart disj wy hz lx)
    (fun _ ↦ (0 : Fin 1))
  have rest (v) (n : ¬ B v) (e : ¬ ((L v ∧ ¬ B v) ∨ (H v ∧ ¬ Both M H W (7-b) v))) :
      W v := by
    rcases cov v with a|a|a
    · exact (e (.inl ⟨a,n⟩)).elim
    · exact (e (.inr ⟨a,fun t ↦ n (pair.contains k cov cut ind apart disj wy hz lx a t)⟩)).elim
    exact a
  refine ⟨f,fun u v r h ↦ ?_⟩
  obtain ⟨g,t,c,e,_⟩ := diff u v r h
  exact ind u v (rest u g t) (rest v c e) r

end RACatalog.S0N2.RA79.IndependentCut
