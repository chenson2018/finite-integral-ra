/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HalfGraphCases

/-! # An opposite-end triangle from a centred return -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C I J : Vertex M} {b d : ℕ}

theorem sameAtBlock {x y z : X} (a : A.val x) (u : A.val y) (v : A.val z)
    (r : Red (M.L x y)) (s : Red (M.L x z)) : M.L x y = M.L x z := by
  obtain ⟨d,k,n⟩ := A.property.allFrom.block x a
  have := n y u
  have := n z v
  unfold Red at r s k
  omega

theorem Mid.splitExternal (m : Mid A B C b) {x : X}
    (bx : B.val x) (cx : C.val x) (ext : External M A.val x) :
    ∃ p, ¬ A.val p ∧ B.val p ∧ Red (M.L x p) ∧
      ∀ h, M.L x h = M.L x p → ¬ C.val h := by
  obtain ⟨p,np,e⟩ := ext 1 (.inl rfl)
  obtain ⟨q,nq,f⟩ := ext 2 (.inr rfl)
  have r : Red (M.L x p) := .inl e
  have s : Red (M.L x q) := .inr f
  rcases (m.centre.cover q).resolve_left nq with u|u
  · have v := ((m.centre.cover p).resolve_left np).resolve_left
      (fun h ↦ by have := sameAtBlock bx h u r s; omega)
    refine ⟨q,nq,u,s,fun t g k ↦ ?_⟩
    have := sameAtBlock cx k v (g.symm ▸ s) r
    omega
  have v := ((m.centre.cover p).resolve_left np).resolve_right
    (fun h ↦ by have := sameAtBlock cx h u r s; omega)
  refine ⟨p,np,v,r,fun t g k ↦ ?_⟩
  have := sameAtBlock cx k u (g.symm ▸ r) s
  omega


theorem excludeLeaf (ab : A.Adj B) (cover : ∀ z, A.val z ∨ B.val z ∨ C.val z) :
    Forces M A.val (fun x ↦ External M A.val x → ¬ A.val x → B.val x → C.val x →
      ∀ y, A.val y → B.val y → Red (M.L y x)) := by
  classical
  by_cases hit : ∃ t, A.val t ∧ B.val t
  · obtain ⟨t,u,v⟩ := hit
    refine ⟨{t},fun x _ test ext ax bx cx y ay by' ↦ reverseRed M ?_⟩
    have r := reverseRed M ((test t (by simp)).mp u)
    rw [ext.saturate ab B.property.allFrom.block C.property.allFrom.block
      cover ax bx cx u v r ay by']
    exact r
  exact ⟨∅,fun _ _ _ _ _ _ _ y ay by' ↦ (hit ⟨y,ay,by'⟩).elim⟩

/-- If no triangle exists, take a fresh pair of extreme points.
The high point is exclusive to the leaf. The return order then
puts the middle in at least one of the two leaves. -/
private theorem EndReturn.linkLocal (r : EndReturn A B C b d) (m : Mid A B C b)
    (ab : EndForces M A.val B.val (7 - b)) (ac : EndForces M A.val C.val (7 - b))
    (no : ∀ D : Vertex M, D.EndAt b → EndFrom M D.val B.val b → ¬ EndFrom M D.val A.val b)
    (F : Finset X) :
    ∃ x h w, M.L h w = b ∧ M.L w x = b ∧ ¬ A.val w ∧ ¬ A.val h ∧
      (∀ t ∈ F, (A.val t ↔ Red (M.L t x)) ∧ (Red (M.L t x) ∨ M.L t x = 7 - b)) ∧
      ∀ t ∈ F, Red (M.L t h) ∨ M.L t h = b := by
  classical
  have blue := r.blue
  have lEnd := r.leftEnd
  have hEnd := r.rightEnd
  obtain ⟨E,e⟩ := ab.pair ac
  obtain ⟨T,t⟩ := (forcesNotOfNotFrom (noSelf A)).both
    ((excludeLeaf m.left m.centre.cover).both
      (excludeLeaf m.right (C := B) (fun z ↦ by have := r.cover z; tauto)))
  have s := A.property.finiteExceptions
  obtain ⟨x,o,f⟩ := r.leftEnd (F ∪ E ∪ T ∪ s.toFinset)
  obtain ⟨bx,cx⟩ := e x (fun z ↦ o (by simp [z])) (fun y z ↦ f y (by simp [z]))
  obtain ⟨ax,lb,lc⟩ := t x (fun z ↦ o (by simp [z])) (fun y z ↦ (f y (by simp [z])).1)
  have ext : External M A.val x := by
    by_contra bad
    exact o (Finset.mem_union_right _ (s.mem_toFinset.mpr bad))
  obtain ⟨p,np,_,r,avoid⟩ := m.splitExternal bx cx ext
  obtain ⟨D,d,_,k⟩ := signedExtreme (M := M) blue x (rr r)
  have good (G : Finset X) :
      ∃ h ∉ G, B.val h ∧ ¬ C.val h ∧ Red (M.L h x) ∧
        ∀ y ∈ G, (D.val y ↔ Red (M.L y h)) ∧ (Red (M.L y h) ∨ M.L y h = b) := by
    obtain ⟨h,u,v,g⟩ := k (insert p G)
    have eq := (rev (rr r) v).trans (rd r)
    refine ⟨h,fun z ↦ u (by simp [z]),?_,avoid _ eq,v.symm ▸ rr r,fun y z ↦ g y (by simp [z])⟩
    by_contra n
    exact m.order h p n (avoid _ eq) np (avoid _ rfl)
      ((g p (by simp)).2.resolve_left (comparable M r rfl eq))
  have db : EndFrom M D.val B.val b := by
    intro G
    obtain ⟨h,u,v,_,_,g⟩ := good G
    exact ⟨h,u,v,fun y z ↦ (g y z).1,fun y z ↦ (g y z).2⟩
  have force : EndForces M D.val (fun x ↦ ¬ A.val x) b := by
    apply endForcesOfNoMiss
    simpa using no D d db
  obtain ⟨G,g⟩ := force
  obtain ⟨h,u,_,ch,hx,v⟩ := good (F ∪ G)
  have ah := g h (fun z ↦ u (by simp [z])) (fun y z ↦ v y (by simp [z]))
  obtain ⟨w,hw,wx⟩ := middle M blue hx
  refine ⟨x,h,w,hw,wx,?_,ah,fun y z ↦ f y (by simp [z]),fun y z ↦ (v y (by simp [z])).2⟩
  intro aw
  apply rb _ blue wx
  by_cases bw : B.val w
  · exact lb ext ax bx cx w aw bw
  exact lc ext ax cx bx w aw (by_contra fun cw ↦ m.order w h bw cw ah ch hw)

/-- The two contacts at a centre prevent asymmetric contact from it
to any other limiting red neighbourhood. -/
theorem Mid.reflects (m : Mid I J A b) (all : EndReflection M) (j : J.IsEnd)
    (i : I.IsEnd) {k : ℕ} (v : Blue k) : ReflectsAt M I.val k := by
  have ai : A.Adj I := by
    intro F
    obtain ⟨w,o,h,t⟩ := m.centre.right F
    exact ⟨w,o,h.1,t⟩
  intro Q t
  exact all.atCentre m.centre.cover J.property A.property
    (From.forceEnd (m.left.endSymm all i j) all v) (From.forceEnd ai all v) t

theorem EndReturn.localTriangle (r : EndReturn I J A b d) (m : Mid I J A b)
    (back : ReflectsAt M I.val (7 - b))
    (ij : EndForces M I.val J.val (7 - b)) (ia : EndForces M I.val A.val (7 - b)) :
    ∃ H : Vertex M, H.EndAt b ∧ EndFrom M H.val I.val b ∧ EndFrom M H.val J.val b := by
  classical
  by_contra fail
  choose x h w hw wx outW outH low high using
    r.linkLocal m ij ia (fun H e j i ↦ fail ⟨H,e,i,j⟩)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨F,f⟩ := forcesNotOfNotFrom (noSelf I)
  have avoidTest (z : Finset X → X) (out : ∀ i, ¬ I.val (z i)) :=
    endUltrafilterTest (b := 7 - b) I.val U z
      (fun hit ↦ False.elim (hit.exists.elim fun i t ↦ out i t)) (fun _ {_} t ↦ back t)
  obtain ⟨t,o,⟨u,v⟩,s,_⟩ := ((avoidTest h outH).pair (avoidTest w outW)).sample r.leftEnd F
  have it := f t o s
  have avoid (z : Finset X → X) (out : ∀ G, ¬ I.val (z G))
      (test : (∀ᶠ G in (U : Filter (Finset X)), Red (M.L (z G) t)) ↔
        ∀ᶠ G in (U : Filter (Finset X)), I.val (z G)) :
      ∀ᶠ G in (U : Filter (Finset X)), ¬ Red (M.L t (z G)) := by
    apply Ultrafilter.frequently_iff_eventually.mp
    apply not_eventually.mp
    exact fun h ↦ ((test.mp (h.mono fun _ q ↦ reverseRed M q)).and
      (Eventually.of_forall out)).exists.elim fun _ q ↦ q.2 q.1
  have mem := (eventually_ge_atTop ({t} : Finset X)).filter_mono
    (Ultrafilter.of_le (atTop : Filter (Finset X)))
  obtain ⟨G,g,a,c⟩ := (mem.and ((avoid h outH u).and (avoid w outW v))).exists
  have i := g (Finset.mem_singleton_self t)
  obtain ⟨p,q⟩ := low G t i
  exact tri r.blue ((flip M (br r.blue) (q.resolve_left (mt p.mpr it))).trans (bd r.blue))
    (step M r.blue ((high G t i).resolve_left a) (hw G) c) (wx G)

theorem EndReturn.openTriangle (r : EndReturn I J A b d) (m : Mid I J A b)
    (all : EndReflection M) : ∃ H : Vertex M, H.EndAt b ∧ I.Adj H ∧ J.Adj H := by
  have i := r.leftEnd.isEnd (br r.blue)
  have j := r.rightEnd.isEnd r.blue
  have a : A.Adj I := by
    intro F
    obtain ⟨w,o,h,t⟩ := m.centre.right F
    exact ⟨w,o,h.1,t⟩
  obtain ⟨H,e,u,v⟩ := r.localTriangle m (m.reflects all j i (br r.blue))
    (From.forceEnd (m.left.endSymm all i j) all (br r.blue)) (From.forceEnd a all (br r.blue))
  exact ⟨H,e,(u.fromSupport.forceEnd all (br r.blue)).sample r.leftEnd |>.fromSupport,
    (v.fromSupport.forceEnd all r.blue).sample r.rightEnd |>.fromSupport⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
