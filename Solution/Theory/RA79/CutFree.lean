/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailIteration
public import Solution.Theory.RA79.GapRoot

/-!
# Iteration at one recurrent upper vertex

Fix i in H below arbitrarily high members of the independent separator W.
At every lower red neighbour p of i with an exit to W, the signed order
through i ends inside W. All late returns belong to this same block of
lower neighbours. No colour hypothesis on H is needed.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {x y z i p v : X}

def Fibre (M : code.Rep X) (L W : X → Prop) (b : ℕ) (i p : X) :=
  L p ∧ Red (M.L p i) ∧ ∃ v, W v ∧ M.L p v = b

variable (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
include k cov cut ind

omit cov cut in
private theorem noBack {w q s : X} (wv : W v) (pv : M.L p v = b)
    (ww : W w) (vw : M.L v w = b) (wq : M.L w q = b)
    (ws : W s) (qs : M.L q s = b) (sp : M.L s p = b) : False :=
  tri k vw (step M k wq qs (ind _ _ ww ws)) (step M k sp pv (ind _ _ ws wv))

/-- One common successor in W above the exit suffices. Every late
neighbour of this sign lies in W above i. -/
theorem fibreTail {w : X} (a : H i) (l : L p) (r : Red (M.L p i))
    (wv : W v) (pv : M.L p v = b) (ww : W w) (vw : M.L v w = b)
    (iw : M.L i w = b) :
    ∃ t, W t ∧ M.L p t = M.L p i ∧
      ∀ h, M.L p h = M.L p i → M.L t h = b →
        W h ∧ M.L i h = b ∧ ∀ q, M.L h q = b → M.L q p = b → Fibre M L W b i q := by
  have ne : p ≠ w := by
    rintro rfl
    have := flip M k pv; unfold Blue at k; omega
  obtain ⟨t,pt,wt⟩ := bracket M r k ne
  have it := step M k iw wt (comparable M r rfl pt)
  have place {h} (ph : M.L p h = M.L p i) (ih : M.L i h = b)
      (no : ∀ s, W s → M.L h s = b → M.L s p = b → False) : W h := by
    apply ((cov h).resolve_left fun lh ↦ cut _ _ a lh ih).resolve_left
    intro u
    obtain ⟨s,hs,sp⟩ := middle M k (reverseRed M (ph.symm ▸ r))
    exact no s (((cov s).resolve_left fun j ↦ cut _ _ u j hs).resolve_left
      fun j ↦ cut _ _ j l sp) hs sp
  have wt' := place pt it (fun _ ↦ noBack k ind wv pv ww vw wt)
  have above {h} (ph : M.L p h = M.L p i) (th : M.L t h = b) :
      W h ∧ M.L i h = b ∧ ∀ s, W s → M.L h s = b → M.L s p = b → False := by
    have ih := step M k it th (comparable M r rfl ph)
    have vt := step M k vw wt (ind _ _ wv wt')
    have no := fun s ↦ noBack (s := s) k ind wv pv wt' vt th
    exact ⟨place ph ih no,ih,no⟩
  refine ⟨t,wt',pt,fun h ph th ↦ ?_⟩
  obtain ⟨wh,ih,no⟩ := above ph th
  refine ⟨wh,ih,fun q hq qp ↦ ?_⟩
  have lq := (cov q).resolve_right fun g ↦
    g.elim (fun j ↦ cut _ _ j l qp) (fun j ↦ no q j hq qp)
  have red : Red (M.L i q) := by_contra fun n ↦ cut _ _ a lq (step M k ih hq n)
  have diff : p ≠ q := by intro e; rw [e,M.L_self] at qp; unfold Blue at k; omega
  obtain ⟨u,pu,qu⟩ := bracket M r k diff
  have hu := step M k hq qu (comparable M r ph pu)
  exact ⟨lq,reverseRed M red,u,(above pu (step M k th hu (comparable M r pt pu))).1,qu⟩

/-- If i does not recur, its red contact with W persists above every
exit from p. All witnesses of the corresponding sign above the exit
must stay on the lower side. -/
theorem nonrecurrent (a : H i) (l : L p) (r : Red (M.L p i))
    (wv : W v) (pv : M.L p v = b) (no : ¬ Repeat M W b i i) :
    (∀ w, W w → M.L v w = b → Red (M.L i w)) ∧
    ∀ w, W w → M.L v w = b → ∀ q, M.L p q = M.L p i → M.L w q = b → L q := by
  classical
  have hit (w) (ww : W w) (vw : M.L v w = b) : Red (M.L i w) := by
    obtain ⟨s,is',sp⟩ := middle M k (reverseRed M r)
    have ws := ((cov s).resolve_left fun j ↦ cut _ _ a j is').resolve_left
      fun j ↦ cut _ _ j l sp
    have sv := step M k sp pv (ind _ _ ws wv)
    have sw := step M k sv vw (ind _ _ ws ww)
    by_contra n
    obtain ⟨t,_,pt,tail⟩ := fibreTail k cov cut ind a l r wv pv ww vw (step M k is' sw n)
    apply no
    intro F
    obtain ⟨h,ph,hi⟩ := extreme M r k p (insert t F)
    obtain ⟨wh,ih,_⟩ := tail h ph ((hi _ (by simp)).resolve_left (comparable M r pt ph))
    exact ⟨h,wh,fun x e ↦ hi x (Finset.mem_insert_of_mem e),ih,ih⟩
  refine ⟨hit,fun w ww vw q pq wq ↦ ?_⟩
  apply (cov q).resolve_right
  rintro (u|u)
  · obtain ⟨s,qs,sp⟩ := middle M k (reverseRed M (pq.symm ▸ r))
    exact noBack k ind wv pv ww vw wq (((cov s).resolve_left fun j ↦ cut _ _ u j qs).resolve_left
      fun j ↦ cut _ _ j l sp) qs sp
  exact comparable M r rfl pq (hit q u (step M k vw wq (ind _ _ wv u)))

/-- At a lower point with an exit, all upper neighbours of the same
red sign agree on recurrence. In fact one high separator point works
simultaneously on any finite sample of them. -/
theorem sharedRecurrence (a : H i) (l : L p) (r : Red (M.L p i))
    (wv : W v) (pv : M.L p v = b) (rep : Repeat M W b i i) (F : Finset X) :
    ∃ h, W h ∧ Extreme M F b h ∧ M.L p h = M.L p i ∧
      ∀ j ∈ F, M.L p j = M.L p i → M.L j h = b := by
  classical
  obtain ⟨w,ww,top,iw,_⟩ := rep {v}
  have vw := (top _ (by simp)).resolve_left (ind _ _ wv ww)
  obtain ⟨t,_,pt,tail⟩ := fibreTail k cov cut ind a l r wv pv ww vw iw
  obtain ⟨h,ph,hi⟩ := extreme M r k p (insert t F)
  have th := (hi _ (by simp)).resolve_left (comparable M r pt ph)
  exact ⟨h,(tail h ph th).1,fun j e ↦ hi j (Finset.mem_insert_of_mem e),ph,
    fun j e pj ↦ (hi j (Finset.mem_insert_of_mem e)).resolve_left (comparable M r pj ph)⟩

/-- Failure of a signed tail in W forces a tail in H red to the
whole final segment of W after a given exit. -/
theorem upperTail {d : ℕ} (hz : H z) (nz : v ≠ z)
    (l : L p) (wv : W v) (pv : M.L p v = b) (r : Red d)
    (no : ¬ ∃ t, W t ∧ M.L p t = d ∧
      ∀ h, M.L p h = d → M.L t h = b →
        W h ∧ ∀ q, M.L h q = b → M.L q p = b → L q) :
    ∃ t, M.L p t = d ∧ ∀ h, M.L p h = d → M.L t h = b →
      H h ∧ ∀ w, W w → M.L v w = b → Red (M.L h w) := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have revCut (s t) (a : L s) (g : H t) (e : M.L s t = 7 - b) :=
    cut t s g a ((flip M (br k) e).trans (bd k))
  obtain ⟨a,_,ha,_,m⟩ := manyExits M (br k) swap revCut ind hz wv nz ∅
  obtain ⟨u,hu,au⟩ := m 1 (.inl rfl)
  obtain ⟨q,hq,aq⟩ := m 2 (.inr rfl)
  let F : Finset X := {a,u,q,v}
  obtain ⟨t,pt,late⟩ := signedThreshold k p r F
  refine ⟨t,pt,fun h ph th ↦ ?_⟩
  have top := late h ph th
  have hh : H h := by
    apply ((cov h).resolve_left ?_).resolve_right
    · intro wh
      have vh := (top v (by simp [F])).resolve_left (ind _ _ wv wh)
      obtain ⟨x,wx,px,tail⟩ := signedTailOfNoReturn k cov cut ind wv hz nz l wh
        (show Red (M.L p h) from ph.symm ▸ r)
        (fun ⟨y,wy,hy,yp⟩ ↦ tri k vh hy (step M k yp pv (ind _ _ wy wv)))
      exact no ⟨x,wx,px.trans ph,fun y py ↦ tail y (py.trans ph.symm)⟩
    intro lh
    have hit (i) (a : H i) (e : i ∈ F) := (top i e).resolve_right (cut _ _ a lh)
    obtain ⟨j,g,n⟩ := neighbourhood M h a (hit a ha (by simp [F]))
    rcases g with rfl|rfl
    · exact n u (hit u hu (by simp [F])) au
    exact n q (hit q hq (by simp [F])) aq
  refine ⟨hh,(nonrecurrent k cov cut ind hh l (ph.symm ▸ r) wv pv ?_).1⟩
  intro rep
  obtain ⟨w,ww,hi,hw,_⟩ := rep {v}
  have vw := (hi _ (by simp)).resolve_left (ind _ _ wv ww)
  obtain ⟨x,wx,px,tail⟩ := fibreTail k cov cut ind hh l (ph.symm ▸ r) wv pv ww vw hw
  apply no
  refine ⟨x,wx,px.trans ph,fun y py xy ↦ ?_⟩
  obtain ⟨wy,_,ret⟩ := tail y (py.trans ph.symm) xy
  exact ⟨wy,fun s ys sp ↦ (ret _ ys sp).1⟩

/-- A uniform threshold suffices to put all points between separator
points into one of three blocks of the kind used for iteration. -/
theorem threeFibres (c : W y) (hz : H z) (nz : y ≠ z) :
    ∃ E G : Finset X, E.card ≤ 3 ∧ ∀ p, Between M L W b G p →
      ∃ i ∈ E, H i ∧ Repeat M W b i i ∧ Fibre M L W b i p := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have revCut (s t) (a : L s) (g : H t) (e : M.L s t = 7 - b) :=
    cut t s g a ((flip M (br k) e).trans (bd k))
  obtain ⟨a,_,ha,_,m⟩ := manyExits M (br k) swap revCut ind hz c nz ∅
  obtain ⟨u,hu,au⟩ := m 1 (.inl rfl)
  obtain ⟨q,hq,aq⟩ := m 2 (.inr rfl)
  let E : Finset X := {a,u,q}
  have bad (i : X) : ∃ F : Finset X,
      ∀ h, W h → Extreme M F b h → M.L i h = b → Repeat M W b i i := by
    by_cases r : Repeat M W b i i
    · exact ⟨∅,fun _ _ _ _ ↦ r⟩
    unfold Repeat at r
    push Not at r
    obtain ⟨F,g⟩ := r
    exact ⟨F,fun h w hi ih ↦ (g h w hi ih ih).elim⟩
  choose F test using bad
  refine ⟨E,E ∪ E.biUnion F,?_,?_⟩
  · have := Finset.card_insert_le a ({u,q} : Finset X)
    have := Finset.card_insert_le u ({q} : Finset X)
    unfold E
    simp only [Finset.card_singleton] at *
    omega
  rintro p ⟨l,⟨h,wh,hi,hp⟩,exit⟩
  by_contra no
  have hit (i) (a : H i) (e : i ∈ E) : Red (M.L i h) := by
    apply (hi i (Finset.mem_union_left _ e)).resolve_right
    intro ih
    have red : Red (M.L i p) := by_contra fun n ↦ cut _ _ a l (step M k ih hp n)
    exact no ⟨i,e,a,test i h wh (fun x f ↦ hi x (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,e,f⟩))) ih,l,reverseRed M red,exit⟩
  obtain ⟨j,g,n⟩ := neighbourhood M h a (hit a ha (by simp [E]))
  rcases g with rfl|rfl
  · exact n u (hit u hu (by simp [E])) au
  exact n q (hit q hq (by simp [E])) aq

/-- Every finite threshold still allows infinitely many lower points
between two separator points. -/
theorem infiniteBetween (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z)
    (G : Finset X) : Set.Infinite {p | Between M L W b G p} := by
  classical
  intro fin
  obtain ⟨l,t,_,_,r,tail⟩ := signedTail k cov cut ind lx c hx hz nz
  obtain ⟨h,lh,hi⟩ := extreme M r k l (insert t (G ∪ fin.toFinset))
  have th := (hi t (by simp)).resolve_left (comparable M r rfl lh)
  obtain ⟨wh,mid⟩ := tail h lh th
  obtain ⟨p,hp,pl⟩ := middle M k (reverseRed M (lh.symm ▸ r))
  have lp := mid p hp pl
  have ne : l ≠ p := by intro e; rw [e,M.L_self] at pl; unfold Blue at k; omega
  obtain ⟨s,ls,ps⟩ := bracket M r k ne
  have hs := step M k hp ps (comparable M r lh ls)
  have ws := (tail s ls (step M k th hs (comparable M r rfl ls))).1
  have f : Between M L W b G p :=
    ⟨lp,⟨h,wh,fun i e ↦ hi i (by simp [e]),hp⟩,s,ws,ps⟩
  have g := hi p (Finset.mem_insert_of_mem (Finset.mem_union_right _ (fin.mem_toFinset.mpr f)))
  rw [flip M k hp] at g
  unfold Red Blue at *
  omega

/-- One fixed upper vertex gives an infinite block closed under every
sufficiently late return in the sign pointing to that vertex. -/
theorem fibreIteration (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z) :
    ∃ i, H i ∧ Repeat M W b i i ∧ Set.Infinite {p | Fibre M L W b i p} ∧
      Block M (Fibre M L W b i) ∧ ∀ p, Fibre M L W b i p →
        ∃ t, W t ∧ M.L p t = M.L p i ∧
          ∀ h, M.L p h = M.L p i → M.L t h = b →
            W h ∧ M.L i h = b ∧ ∀ q, M.L h q = b → M.L q p = b → Fibre M L W b i q := by
  classical
  obtain ⟨_,G,_,get⟩ := threeFibres k cov cut ind c hz nz
  obtain ⟨p,g⟩ := (infiniteBetween k cov cut ind lx c hx hz nz G).nonempty
  obtain ⟨a,_,ha,rep,l,r,v,wv,pv⟩ := get p g
  refine ⟨a,ha,rep,?_,?_,?_⟩
  · intro fin
    obtain ⟨w,ww,top,aw,_⟩ := rep {v}
    have vw := (top _ (by simp)).resolve_left (ind _ _ wv ww)
    obtain ⟨t,_,pt,tail⟩ := fibreTail k cov cut ind ha l r wv pv ww vw aw
    obtain ⟨h,ph,hi⟩ := extreme M r k p (insert t fin.toFinset)
    have th := (hi _ (by simp)).resolve_left (comparable M r pt ph)
    obtain ⟨q,hq,qp⟩ := middle M k (reverseRed M (ph.symm ▸ r))
    have m := (tail h ph th).2.2 q hq qp
    have e := hi q (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr m))
    rw [flip M k hq] at e
    unfold Red Blue at *
    omega
  · intro p f
    obtain ⟨d,rd,g⟩ := neighbourhood M a p f.2.1
    exact ⟨d,rd,fun _ h ↦ g _ h.2.1⟩
  rintro p ⟨l,r,v,w,pv⟩
  obtain ⟨s,ws,hi,e,_⟩ := rep {v}
  exact fibreTail k cov cut ind ha l r w pv ws ((hi _ (by simp)).resolve_left (ind _ _ w ws)) e

/-- Both tails are forced unless entire final segments of opposite
signed neighbourhoods form a cyclic rectangle at p. -/
theorem bothOrRectangle (c : W y) (hz : H z) (nz : y ≠ z) :
    ∃ G : Finset X, ∀ p, Between M L W b G p → Both M L W b p ∨
      ∃ d t u, Red d ∧ M.L p t = d ∧ M.L p u = 3 - d ∧
        ∀ h w, M.L p h = d → M.L t h = b → M.L p w = 3 - d → M.L u w = b →
          H h ∧ W w ∧ M.L h w = d := by
  classical
  obtain ⟨_,G,_,get⟩ := threeFibres k cov cut ind c hz nz
  refine ⟨G,fun p g ↦ or_iff_not_imp_left.mpr fun no ↦ ?_⟩
  obtain ⟨i,_,a,rep,l,r,v,wv,pv⟩ := get p g
  obtain ⟨w,ww,hi,iw,_⟩ := rep {v}
  have vw := (hi _ (by simp)).resolve_left (ind _ _ wv ww)
  obtain ⟨s,ws,ps,tail⟩ := fibreTail k cov cut ind a l r wv pv ww vw iw
  have other : ¬ ∃ t, W t ∧ M.L p t = 3 - M.L p i ∧
      ∀ h, M.L p h = 3 - M.L p i → M.L t h = b →
        W h ∧ ∀ q, M.L h q = b → M.L q p = b → L q := by
    intro g'
    apply no
    intro d red
    by_cases e : d = M.L p i
    · subst d
      refine ⟨s,ws,ps,fun h ph sh ↦ ?_⟩
      obtain ⟨wh,_,ret⟩ := tail h ph sh
      exact ⟨wh,fun q hq qp ↦ (ret q hq qp).1⟩
    rwa [show d = 3 - M.L p i by unfold Red at *; omega]
  have ne : v ≠ i := by intro eq; rw [eq] at pv; exact rb r k pv
  obtain ⟨t,pt,rule⟩ := upperTail k cov cut ind a ne l wv pv (rr r) other
  obtain ⟨u,pu,top⟩ := extreme M r k p {s,v}
  have su := (top s (by simp)).resolve_left (comparable M r ps pu)
  have wu := (tail u pu su).1
  have vu := (top v (by simp)).resolve_left (ind _ _ wv wu)
  refine ⟨_,t,u,rr r,pt,pu.trans (rd r).symm,fun h j ph th pj uj ↦ ?_⟩
  rw [rd r] at pj
  have wj := (tail j pj (step M k su uj (comparable M r ps pj))).1
  obtain ⟨hh,hit⟩ := rule h ph th
  exact ⟨hh,wj,(cyc (rr r) ph (pj.symm ▸ r) (hit j wj (step M k vu uj (ind _ _ wv wj)))).2⟩

/-- Convex blue contacts at p suffice in place of any colouring condition. -/
theorem bothOfFlat (c : W y) (hz : H z) (nz : y ≠ z) :
    ∃ G : Finset X, ∀ p, Between M L W b G p → IntervalEdge.Flat M p → Both M L W b p := by
  classical
  obtain ⟨G,m⟩ := bothOrRectangle k cov cut ind c hz nz
  refine ⟨G,fun p g f ↦ (m p g).resolve_right ?_⟩
  rintro ⟨d,t,u,r,pt,pu,all⟩
  obtain ⟨h,ph,hi⟩ := extreme M r k p {t}
  obtain ⟨w,pw,top⟩ := extreme M (rr r) k p {u}
  have th := (hi _ (by simp)).resolve_left (comparable M r pt ph)
  have uw := (top _ (by simp)).resolve_left (comparable M (rr r) pu pw)
  have hit {i j} (pi : M.L p i = d) (ti : M.L t i = b) (pj : M.L p j = 3 - d)
      (uj : M.L u j = b) : Red (M.L j i) :=
    reverseRed M ((all i j pi ti pj uj).2.2.symm ▸ r)
  exact IntervalEdge.sameEnd f r k pw ph
    ⟨t,pt,fun _ pi ti ↦ hit pi ti pw uw⟩
    ⟨u,pu,fun _ pj uj ↦ reverseRed M (hit ph th pj uj)⟩ (hit ph th pw uw)

end RACatalog.S0N2.RA79.IndependentCut
