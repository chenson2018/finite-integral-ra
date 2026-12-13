/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailIndependent

/-!
# Comparing the signs on the two diagonals of a return
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {G : Finset X}
  {p y z t x : X} (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (ap : L p) (bp : Both M L W b p)
  (apart : ∀ q, L q → ¬ W q)
  (safe : ∀ x, Between M L W b G x → ¬ Red (M.L p x))
  (below : ∀ x, Between M L W b G x → M.L x p = b → Both M L W b x)
  (wy : W y) (py : M.L p y = b) (hu : ∃ u, H u ∧ y ≠ u)
  (no : ∀ x, L x → Red (M.L p x) → Red (M.L x y) →
    (∃ t, Between M L W b G t ∧ M.L x t = b ∧ M.L t p = b) →
    ¬ ∃ v, W v ∧ M.L y v = b ∧ M.L v x = b)

include k in
/-- Every red neighbour of a point with both tails has an exit to W. -/
theorem contactExit (a : Both M L W b p) (r : Red (M.L p x)) :
    ∃ v, W v ∧ M.L x v = b := by
  classical
  obtain ⟨t,_,pt,tail⟩ := a _ r
  obtain ⟨v,pv,hi⟩ := extreme M r k p {x,t}
  have tv := (hi t (by simp)).resolve_left (comparable M r pt pv)
  exact ⟨v,(tail v pv tv).1,(hi x (by simp)).resolve_left (comparable M r rfl pv)⟩

include k cov cut ind ap bp apart safe below wy py hu no

/-- On a return p < y < z < t < p, the signs from p to z and from
t to y agree. The auxiliary witness x gives another return at p with
the opposite sign. -/
theorem compareReturn (wz : W z) (high : Extreme M G b z) (at' : Between M L W b G t)
    (yz : M.L y z = b) (zt : M.L z t = b) (tp : M.L t p = b) :
    M.L t y = M.L p z ∧
    ∃ x w r, L x ∧ M.L p x = M.L p z ∧ M.L x y = M.L t y ∧
      W w ∧ Extreme M G b w ∧ M.L y w = b ∧ M.L w r = b ∧ M.L r x = b ∧
      Between M L W b G r ∧ M.L r p = b ∧ M.L p w = 3 - M.L p z := by
  classical
  have ty := diagonal M k tp py yz zt
  have pz := diagonal M k py yz zt tp
  have ne : p ≠ y := by intro e; rw [e,M.L_self] at py; unfold Blue at k; omega
  obtain ⟨x,px,yx⟩ := Deletion.both pz (reverseRed M ty) ne (fun h ↦ rb h k py)
  have xy : M.L x y = M.L t y := by
    rw [M.L_conv sound.lawful y x,M.L_conv sound.lawful y t,yx]
  have rx : Red (M.L p x) := px.symm ▸ pz
  have ry : Red (M.L x y) := xy.symm ▸ ty
  have nzx : M.L z x ≠ b := by
    intro zx
    rcases cov x with a|h|w
    · exact safe x ⟨a,⟨z,wz,high,zx⟩,contactExit k bp rx⟩ rx
    · obtain ⟨v,xv,vp⟩ := middle M k (reverseRed M rx)
      have c := ((cov v).resolve_left fun l ↦ cut _ _ h l xv).resolve_left
        fun s ↦ cut _ _ s ap vp
      exact ind y v wy c (diagonal M k yz (step M k zx xv (ind _ _ wz c)) vp py)
    exact ind x y w wy ry
  have xt : M.L x t = b := by
    have nt := sameRed M ry xy
    have e : x ≠ t := by intro g; exact nzx (g.symm ▸ zt)
    have nz := mt (M.eq_zero_iff _ _).mp e
    have lt : M.L x t < 5 := M.lt _ _
    by_contra n
    have tx := (flip M (br k) (show M.L x t = 7 - b by unfold Red Blue at *; omega)).trans (bd k)
    exact nzx (step M k zt tx (comparable M pz rfl px))
  have lx := ((cov x).resolve_right fun g ↦ g.elim
    (fun h ↦ cut _ _ h at'.1 xt) (fun w ↦ ind x y w wy ry))
  obtain ⟨u,a,e⟩ := hu
  obtain ⟨s,_,xs,tail⟩ :=
    signedTailOfNoReturn k cov cut ind wy a e lx wy ry (no x lx rx ry ⟨t,at',xt,tp⟩)
  obtain ⟨E,sub,rule⟩ := avoid k ind apart (insert t G)
  obtain ⟨w,xw,hi⟩ := extreme M ry k x (insert y (insert s E))
  have sw := (hi s (by simp)).resolve_left (comparable M ry xs xw)
  obtain ⟨ww,mid⟩ := tail w xw sw
  have yw := (hi y (by simp)).resolve_left (ind y w wy ww)
  have big : Extreme M E b w := fun q i ↦ hi q (by simp [i])
  have top : Extreme M G b w := fun q i ↦ big q (sub (Finset.mem_insert_of_mem i))
  obtain ⟨r,wr,rrx⟩ := middle M k (reverseRed M (xw.symm ▸ ry))
  have diff : x ≠ r := by intro g; rw [g,M.L_self] at rrx; unfold Blue at k; omega
  obtain ⟨v,xv,rv⟩ := bracket M ry k diff
  have wv := step M k wr rv (comparable M ry xw xv)
  have wv' := (tail v xv (step M k sw wv (comparable M ry xs xv))).1
  have ar : Between M L W b G r := ⟨mid _ wr rrx,⟨w,ww,top,wr⟩,v,wv',rv⟩
  have nr := rule w ww big r ar.1 wr t (by simp) (below t at' tp)
  have rt := step M k rrx xt fun e ↦ nr (reverseRed M e)
  have rp := step M k rt tp fun e ↦ safe _ ar (reverseRed M e)
  have m := cyc pz px (diagonal M k py yw wr rp) (show Red (M.L x w) from xw.symm ▸ ry)
  exact ⟨xy.symm.trans (xw.symm.trans m.2),x,w,r,lx,px,xy,ww,top,yw,wr,rrx,ar,rp,m.1⟩

/-- The two red signs force contradictory orders on the witnesses. -/
theorem coreRed :
    False := by
  classical
  have get (d) (rd : Red d) : ∃ x w r, L x ∧ M.L p x = d ∧ M.L x y = d ∧
      W w ∧ Extreme M G b w ∧ M.L w r = b ∧ M.L r x = b ∧
      M.L p w = 3 - d ∧ M.L r y = 3 - d := by
    obtain ⟨s,_,ps,tail⟩ := bp d rd
    obtain ⟨z,pz,hi⟩ := extreme M rd k p (insert y (insert s G))
    have sz := (hi s (by simp)).resolve_left (comparable M rd ps pz)
    obtain ⟨wz,mid⟩ := tail _ pz sz
    have yz := (hi y (by simp)).resolve_left (ind _ _ wy wz)
    have high : Extreme M G b z := fun q i ↦ hi q (by simp [i])
    obtain ⟨t,zt,tp⟩ := middle M k (reverseRed M (pz.symm ▸ rd))
    have diff : p ≠ t := by intro g; rw [g,M.L_self] at tp; unfold Blue at k; omega
    obtain ⟨v,pv,tv⟩ := bracket M rd k diff
    have zv := step M k zt tv (comparable M rd pz pv)
    have wv := (tail v pv (step M k sz zv (comparable M rd ps pv))).1
    have a : Between M L W b G t := ⟨mid _ zt tp,⟨z,wz,high,zt⟩,v,wv,tv⟩
    obtain ⟨ty,x,w,r,lx,px,xy,ww,top,yw,wr,rx,ar,rp,pw⟩ :=
      compareReturn k cov cut ind ap bp apart safe below wy py hu no wz high a yz zt tp
    have ry := (compareReturn k cov cut ind ap bp apart safe below wy py hu no ww top ar yw wr rp).1
    rw [pz] at pw
    exact ⟨x,w,r,lx,px.trans pz,xy.trans (ty.trans pz),ww,top,wr,rx,pw,ry.trans pw⟩
  obtain ⟨a,u,r,la,pa,ay,wu,hi,ur,ra,pu,ry⟩ := get 1 (.inl rfl)
  obtain ⟨c,v,s,lc,pc,cy,wv,top,vs,sc,pv,sy⟩ := get 2 (.inr rfl)
  have nr : ¬ Red (M.L a c) := by
    intro e
    have f := cyc e rfl (reverseRed M (.inl pa)) (reverseRed M (.inr pc))
    have g := cyc e rfl (.inl ay) (.inr cy)
    have h := rev (.inl rfl) pa
    omega
  have ac : M.L a c ≠ b := by
    intro e
    have uc := step M k ur (step M k ra e (sameRed M (.inr ry) (ry.trans cy.symm)))
      (comparable M (.inr rfl) pu pc)
    exact safe c ⟨lc,⟨u,wu,hi,uc⟩,contactExit k bp (.inr pc)⟩ (.inr pc)
  have ca : M.L c a = b := by
    have ne : a ≠ c := by intro e; rw [e,pc] at pa; omega
    have nz := mt (M.eq_zero_iff _ _).mp ne
    have lt : M.L a c < 5 := M.lt _ _
    exact (flip M (br k) (show M.L a c = 7 - b by unfold Red Blue at *; omega)).trans (bd k)
  have va := step M k vs (step M k sc ca (sameRed M (.inl sy) (sy.trans ay.symm)))
    (comparable M (.inl rfl) pv pa)
  exact safe a ⟨la,⟨v,wv,top,va⟩,contactExit k bp (.inl pa)⟩ (.inl pa)

end RACatalog.S0N2.RA79.IndependentCut
