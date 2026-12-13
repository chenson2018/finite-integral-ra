/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullSplit

/-! # Combining a full complement with a smaller type -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

/-- The first complement D is full. The opposite block B contains
D and its lower complement E omits at least one sign. -/
structure FullSmall (M : code.Rep X) (L H W : X → Prop) (b : ℕ)
    (A B : X → Prop) : Prop extends Mixed M L H W b A where
  low : Active M H L W (7 - b) B
  put : ∀ i, H i → ¬ A i → B i
  small : ∀ u, L u → ¬ B u → ¬ Both M L W b u

variable (g : FullSmall M L H W b A B)

include k cov cut ind apart disj wy hz g

/-- In one direction, all points of D receive a red edge from E.
The same direction gives every member of E a full target. -/
theorem FullSmall.links :
    ∃ d, Red d ∧ (∀ v, L v → ¬ B v → FullTarget M L H W b d v) ∧
      ∀ i, H i → ¬ A i → ∃ u, FullTarget M L H W b d u ∧ M.L u i = d := by
  classical
  have touches (i) (h : H i) (n : ¬ A i) :
      ∃ u, L u ∧ ¬ B u ∧ Red (M.L u i) := by
    obtain ⟨p,q,l,m,ip,pq,qi,_⟩ := g.a.triangle h n (.inl rfl)
    by_cases bp : B p
    · exact ⟨q,m,fun bq ↦ BlockPath g.low.block (.inl rfl) ip pq (g.put i h n) bp bq,.inl qi⟩
    exact ⟨p,l,bp,reverseRed M (.inl ip)⟩
  obtain ⟨j,hj,nj⟩ := g.a.nonempty k cov cut ind disj wy hz
  obtain ⟨u,l,n,r⟩ := touches j hj nj
  have t := (upperIff k cov cut ind apart disj wy hz l hj r).mp (g.a.core j hj nj)
  have a : Single M L W (7 - b) (M.L u j) u :=
    ⟨l,g.low.core u l n,by rwa [bd k],by rw [bd k]; exact g.small u l n⟩
  have all (v) (m : L v) (o : ¬ B v) := a.ofCover g.low.toUniformCover n r m o
  refine ⟨_,r,fun v m o ↦ ?_,fun i h s ↦ ?_⟩
  · obtain ⟨i,f,ui,e⟩ := g.low.sample u l n _ r {v} ∅
    have good : FullTarget M L H W b (M.L u j) u := ⟨a,j,hj,g.full j hj nj,rfl⟩
    have both := good.all k cov cut ind apart disj wy f.1 l r f.1 ui
    exact ⟨all v m o,i,f.1,both,e v (by simp) m o⟩
  obtain ⟨v,m,o,e⟩ := touches i h s
  have ret := (upperIff k cov cut ind apart disj wy hz m h e).mp (g.a.core i h s)
  have vi := (all v m o).eq r e (by rw [bd k]; exact ret)
  exact ⟨v,⟨all v m o,i,h,g.full i h s,vi⟩,vi⟩

include lx

theorem FullSmall.block : Block M (fun v ↦ (L v ∧ ¬ B v) ∨ (H v ∧ ¬ B v)) := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (a : H v) (e : M.L s v = 7 - b) :=
    cut v s a l ((flip M (br k) e).trans (bd k))
  obtain ⟨d,r,all,link⟩ := g.links k cov cut ind apart disj wy hz
  have put (i) (h : H i ∧ ¬ B i) : A i := by_contra fun n ↦ h.2 (g.put i h.1 n)
  have no (v i) (l : L v ∧ ¬ B v) (h : H i ∧ ¬ B i) (vi : M.L v i = d) : False := by
    have t := all v l.1 l.2
    have bi := t.all k cov cut ind apart disj wy hz lx r h.1 vi
    obtain ⟨w,ww,iw⟩ := g.low.exit i h.2
    obtain ⟨u,m,iu⟩ := bothAtExit M (br k) swap rc ind h.1 ww iw (rr r)
    obtain ⟨j,a,ij⟩ := bothAtExit M (br k) swap rc ind h.1 ww iw r
    have ui := (rev (rr r) iu).trans (rd r)
    have au : A u := by_contra fun n ↦
      g.noEdge k cov cut ind apart disj wy hz lx r t h.1 vi (g.full u m n) ui
    have nj : ¬ A j := fun b ↦ BlockPath g.a.block r ui ij au (put i h) b
    obtain ⟨p,f,pj⟩ := link j a nj
    exact g.noEdge k cov cut ind apart disj wy hz lx r f a pj bi ij
  intro i hi
  rcases hi with l|h
  · refine ⟨d,r,fun v m e ↦ ?_⟩
    rcases m with a|a
    · exact g.low.free i v l a (e.symm ▸ r)
    exact no i v l a e
  by_cases hit : ∃ u, L u ∧ ¬ B u ∧ M.L i u = d
  · obtain ⟨u,l,n,iu⟩ := hit
    refine ⟨3 - d,rr r,fun v m e ↦ ?_⟩
    have vi := (rev (rr r) e).trans (rd r)
    rcases m with a|a
    · exact no v i a h vi
    obtain ⟨bi,j,hj,o,ij⟩ := g.path k cov cut ind apart disj wy hz lx r
      (all u l n) (put v a) vi h.1 iu (g.low.exit i h.2)
    obtain ⟨p,f,pj⟩ := link j hj o
    exact g.noEdge k cov cut ind apart disj wy hz lx r f hj pj bi ij
  obtain ⟨e,s,miss⟩ := g.a.block i (put i h)
  refine ⟨e,s,fun v m iv ↦ ?_⟩
  rcases m with a|a
  · have ne : M.L i v ≠ d := fun f ↦ hit ⟨v,a.1,a.2,f⟩
    exact no v i a h (by have := rev s iv; unfold Red at r s; omega)
  exact miss v (put v a) iv

theorem FullSmall.five : Colourable M 5 := by
  obtain ⟨f,diff⟩ := palette M g.low.block (g.block k cov cut ind apart disj wy hz lx)
    (fun _ ↦ (0 : Fin 1))
  have rest (v) (n : ¬ B v) (e : ¬ ((L v ∧ ¬ B v) ∨ (H v ∧ ¬ B v))) :
      W v := by have := cov v; tauto
  refine ⟨f,fun u v r h ↦ ?_⟩
  obtain ⟨a,t,c,e,_⟩ := diff u v r h
  exact ind u v (rest u a t) (rest v c e) r

end RACatalog.S0N2.RA79.IndependentCut
