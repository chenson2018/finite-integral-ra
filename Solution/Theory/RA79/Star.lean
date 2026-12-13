/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Recurrence

/-!
# Red edges in a separator cannot form a star

If W separates two blocks in the forward blue direction, deleting any
single vertex from W still leaves a red edge. We need no block hypothesis
on W. When W is itself a block, it contains two disjoint red edges.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

namespace Star

variable {L H W : X → Prop} {e : X} {b : ℕ}
  (blue : b = 3 ∨ b = 4)
  (cover : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b)
  (low : Block M L) (high : Block M H)
  (star : ∀ u v, W u → W v → Red (M.L u v) → u = e ∨ v = e)

private theorem swap (cover : ∀ x, L x ∨ H x ∨ W x) (x) :
    H x ∨ L x ∨ W x := by have := cover x; tauto

include blue in
private theorem reverse {x y : X} (h : M.L x y = 7 - b) : M.L y x = b := by
  rw [flip M (show 7 - b = 3 ∨ 7 - b = 4 by omega) h]
  omega

include blue cut in
private theorem back (x y : X) (lx : L x) (hy : H y) : M.L x y ≠ 7 - b :=
  fun t ↦ cut y x hy lx (reverse M blue t)

include blue cover cut low star

/-- A point of L below the centre has no blue exit to the rest of W. -/
private theorem stop {x y : X} (lx : L x) (xe : M.L x e = b)
    (wy : W y) (ny : y ≠ e) (xy : M.L x y = b) : False := by
  obtain ⟨d,rd,n⟩ := low x lx
  obtain ⟨z,xz,yz⟩ := mixed M blue xy rd
  have before (t) (wt : W t) (tx : M.L t x = b) (r : Red (M.L t y)) : False := by
    have et := (star t y wt wy r).resolve_right ny
    rw [et,flip M blue xe] at tx
    omega
  have matching (t) (wt : W t) (xt : M.L x t = d) (r : Red (M.L t y)) : False := by
    rw [(star t y wt wy r).resolve_right ny,xe] at xt
    unfold Red at rd
    omega
  obtain ⟨wz,p,wp,px,zp⟩ := sandwichAt M blue cover cut lx xy rd n xz yz before matching
  rcases star z p wz wp zp with zc | pc
  · rw [zc,xe] at xz
    unfold Red at rd
    omega
  · rw [pc,flip M blue xe] at px
    omega

omit low in
include high in
private theorem stopHigh {z t : X} (hz : H z) (ez : M.L e z = b)
    (wt : W t) (nt : t ≠ e) (tz : M.L t z = b) : False :=
  stop M (show 7 - b = 3 ∨ 7 - b = 4 by omega) (swap cover) (back M blue cut) high star
    hz (flip M blue ez) wt nt (flip M blue tz)

include high

omit low in
/-- Suppose e < x and x is in L. A neighbour z of the missing sign
at x cannot be in H above e. We would have u < e and v < z with u in H
and v in L. A third neighbour of x below v gives a forbidden exit. -/
private theorem noCross {x z : X} (ex : M.L e x = b)
    (hz : H z) (ez : M.L e z = b) {d} (rd : Red d)
    (miss : ∀ t, L t → M.L x t ≠ d) (xz : M.L x z = d) : False := by
  have dual : 7 - b = 3 ∨ 7 - b = 4 := by omega
  have xe := flip M blue ex
  have ne : x ≠ e := by rintro rfl; rw [M.L_self] at ex; omega
  have apart (t) (xt : M.L x t = d) : t ≠ e := by
    rintro rfl
    unfold Red at rd
    omega
  have side (t) (xt : M.L x t = d) (tz : M.L t z = b) : H t := by
    rcases cover t with l | h | w
    · exact (miss t l xt).elim
    · exact h
    · exact (stopHigh M blue cover cut high star hz ez w (apart _ xt) tz).elim
  obtain ⟨u,xu,eu⟩ := bracket M rd dual ne
  have ue := reverse M blue eu
  have hu := side u xu (step M blue ue ez (comparable M rd xu xz))
  have uz : u ≠ z := by rintro rfl; omega
  obtain ⟨a,ra,no⟩ := high u hu
  obtain ⟨v,uv,zv⟩ := bracket M ra dual uz
  have vz := reverse M blue zv
  have ve : v ≠ e := by rintro rfl; unfold Red at ra; omega
  have lv : L v := by
    rcases cover v with l | h | w
    · exact l
    · exact (no v h uv).elim
    · exact (stopHigh M blue cover cut high star hz ez w ve vz).elim
  have xv : x ≠ v := by rintro rfl; unfold Red at rd; omega
  obtain ⟨t,xt,vt⟩ := bracket M rd dual xv
  have tv := reverse M blue vt
  exact cut t v (side t xt (step M blue tv vz (comparable M rd xt xz))) lv tv

/-- The centre has a successor in W. A common successor with a leaf
cannot be in H. If it belongs to L, use its missing sign to get a
different successor, which must be in W. -/
private theorem beyond {w : X} (ww : W w) (ew : Red (M.L e w)) :
    ∃ z, W z ∧ M.L e z = b := by
  have bound : b < code.k := by change b < 5; omega
  obtain ⟨x,ex,xw⟩ := M.wit e w b (code.conv b) bound (sound.lawful.conv_lt bound)
    (by rcases blue with rfl | rfl <;> rcases ew with h | h <;> rw [h] <;> decide)
  have wx : M.L w x = b := by
    rw [M.L_conv sound.lawful x w,xw,sound.lawful.conv_conv bound]
  have we : w ≠ e := by rintro rfl; rw [M.L_self] at ew; unfold Red at ew; omega
  rcases cover x with l | h | v
  · obtain ⟨d,rd,miss⟩ := low x l
    have ne : x ≠ e := by rintro rfl; rw [M.L_self] at ex; omega
    obtain ⟨z,xz,ez⟩ := bracket M rd blue ne
    refine ⟨z,?_,ez⟩
    exact ((cover z).resolve_left (fun t ↦ miss z t xz)).resolve_left
      (fun t ↦ noCross M blue cover cut high star ex t ez rd miss xz)
  · exact (stopHigh M blue cover cut high star h ex ww we wx).elim
  · exact ⟨x,v,ex⟩

/-- A point in L above e with the same red sign as e at the leaf w. -/
private theorem above {w : X} (ww : W w) (ew : Red (M.L e w)) :
    ∃ x, L x ∧ M.L e x = b ∧ M.L w x = M.L w e := by
  obtain ⟨z,wz,ez⟩ := beyond M blue cover cut low high star ww ew
  have ze : z ≠ e := by rintro rfl; rw [M.L_self] at ez; omega
  have ne : w ≠ z := by rintro rfl; unfold Red at ew; omega
  have we : w ≠ e := by rintro rfl; rw [M.L_self] at ew; unfold Red at ew; omega
  have r := reverseRed M ew
  obtain ⟨x,wx,zx⟩ := bracket M r blue ne
  have ex := step M blue ez zx (comparable M r rfl wx)
  refine ⟨x,?_,ex,wx⟩
  rcases cover x with l | h | v
  · exact l
  · exact (stopHigh M blue cover cut high star h ex wz ze zx).elim
  · have eq := (star w x ww v (wx.symm ▸ r)).resolve_left we
    rw [eq,M.L_self] at ex
    omega

end Star

/-- Every blue separator of two blocks still contains a red edge
after deletion of any one point. -/
theorem separatorAway {L H W : X → Prop} (cover : ∀ x, L x ∨ H x ∨ W x)
    (low : Block M L) (high : Block M H) (cut : ∀ x y, H x → L y → M.L x y ≠ 3)
    (e : X) : ∃ x y, W x ∧ W y ∧ x ≠ e ∧ y ≠ e ∧ Red (M.L x y) := by
  have : Nonempty X := ⟨e⟩
  by_contra! no
  have star (x y) (wx : W x) (wy : W y) (r : Red (M.L x y)) : x = e ∨ y = e :=
    or_iff_not_imp_left.mpr fun a ↦ of_not_not fun b ↦ no x y wx wy a b r
  obtain ⟨x,y,wx,wy,r⟩ := separator M cover low high cut
  obtain ⟨w,ww,ew⟩ : ∃ w, W w ∧ Red (M.L e w) := by
    rcases star x y wx wy r with eq | eq
    · exact ⟨y,wy,eq ▸ r⟩
    · subst y
      exact ⟨x,wx,reverseRed M r⟩
  obtain ⟨u,lu,eu,wu⟩ := Star.above M (.inl rfl) cover cut low high star ww ew
  obtain ⟨v,hv,ev,wv⟩ := Star.above M (.inr rfl) (Star.swap cover)
    (Star.back M (.inl rfl) cut) high low star ww ew
  exact cut v u hv lu (step M (.inl rfl) (flip M (.inr rfl) ev) eu
    (comparable M (reverseRed M ew) wv wu))

/-- In a block, two edges meeting at y have independent other ends. -/
theorem Block.fork {W : X → Prop} (block : Block M W) {x y z}
    (wx : W x) (wy : W y) (wz : W z) (yx : Red (M.L y x)) (yz : Red (M.L y z)) :
    ¬ Red (M.L x z) := by
  obtain ⟨a,ra,n⟩ := block y wy
  have := n x wx
  have := n z wz
  apply comparable M yx rfl
  unfold Red at *
  omega

/-- Two disjoint directed edges in W. -/
def TwoEdges (W : X → Prop) :=
  ∃ x y u v, W x ∧ W y ∧ W u ∧ W v ∧ M.L x y = 1 ∧ M.L u v = 1 ∧
    x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v

/-- Pairwise intersecting edges in a block would form a star. -/
theorem separatorMatching [Nonempty X] {L H W : X → Prop}
    (cover : ∀ x, L x ∨ H x ∨ W x) (low : Block M L) (high : Block M H)
    (cut : ∀ x y, H x → L y → M.L x y ≠ 3) (wall : Block M W) : TwoEdges M W := by
  have edge (e) : ∃ x y, W x ∧ W y ∧ x ≠ e ∧ y ≠ e ∧ M.L x y = 1 := by
    obtain ⟨x,y,wx,wy,nx,ny,r | r⟩ := separatorAway M cover low high cut e
    · exact ⟨x,y,wx,wy,nx,ny,r⟩
    · exact ⟨y,x,wy,wx,ny,nx,by rw [M.L_conv sound.lawful x y,r]; decide⟩
  obtain ⟨e⟩ := ‹Nonempty X›
  obtain ⟨x,y,wx,wy,_,_,xy⟩ := edge e
  by_contra no
  have meet (s t) (ws : W s) (wt : W t) (st : M.L s t = 1) :
      ∃ z, W z ∧ s ≠ z ∧ Red (M.L t z) := by
    obtain ⟨u,v,wu,wv,nu,nv,uv⟩ := edge s
    by_cases tu : t = u
    · exact ⟨v,wv,nv.symm,.inl (tu.symm ▸ uv)⟩
    by_cases tv : t = v
    · subst v
      exact ⟨u,wu,nu.symm,reverseRed M (.inl uv)⟩
    exact (no ⟨s,t,u,v,ws,wt,wu,wv,st,uv,nu.symm,nv.symm,tu,tv⟩).elim
  obtain ⟨z,wz,xz,yz⟩ := meet x y wx wy xy
  obtain ⟨u,v,wu,wv,nu,nv,uv⟩ := edge y
  have nxz := Block.fork M wall wx wy wz (reverseRed M (.inl xy)) yz
  have touch {a b} (wa : W a) (wb : W b) (ab : Red (M.L a b)) :
      a = u ∨ a = v ∨ b = u ∨ b = v := by
    by_contra! n
    obtain ⟨au,av,bu,bv⟩ := n
    rcases ab with h | h
    · exact no ⟨a,b,u,v,wa,wb,wu,wv,h,uv,au,av,bu,bv⟩
    · exact no ⟨b,a,u,v,wb,wa,wu,wv,by rw [M.L_conv sound.lawful a b,h]; decide,
        uv,bu,bv,au,av⟩
  have xu := touch wx wy (.inl xy)
  have zu := touch wz wy (reverseRed M yz)
  apply nxz
  have : x = u ∧ z = v ∨ x = v ∧ z = u := by grind
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl uv
  · exact reverseRed M (.inl uv)

end RACatalog.S0N2.RA79
