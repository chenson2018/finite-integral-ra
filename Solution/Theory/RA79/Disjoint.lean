/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Recurrence
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# An infinite matching with common cyclic completers in 79₈₃

Suppose a finite set meets every red edge inside the separator W.
If no two upper points have infinitely many common upper neighbours,
sufficiently accurate realizations of the middle column inside L must
have red neighbours in L. This gives an ordered matching there.

The argument also works if the upper class has a finite red vertex
cover. Thus at least one of the three classes has no finite cover of
its red edges, giving an infinite matching with common pages.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X) (P : Frame M) (E : Finset X)

/-- No red edge survives inside A after deleting E. -/
def IndependentOff (A : X → Prop) :=
  ∀ ⦃x y⦄, A x → A y → x ∉ E → y ∉ E → ¬ Red (M.L x y)

variable (low : IndependentOff M E P.L) (high : IndependentOff M E P.H)
  (wall : IndependentOff M E P.W)

private def Both (x : X) :=
  ∀ a, Red a → ∃ v, P.H v ∧ v ∉ E ∧ M.L x v = a

private theorem contacts {A B : X → Prop} (ind : IndependentOff M E A) (block : Block M B)
    (cover : ∀ x, A x ∨ P.H x ∨ B x) :
    Set.Finite {x | A x ∧ x ∉ E ∧ ¬ Both M P E x} := by
  classical
  apply finiteSide M E _ block
  rintro x ⟨ax,ox,miss⟩
  unfold Both at miss
  push Not at miss
  obtain ⟨a,ra,no⟩ := miss
  refine ⟨a,ra,fun y xy ↦ or_iff_not_imp_left.mpr fun oy ↦ ?_⟩
  rcases cover y with ay | hy | by'
  · exact (ind ax ay ox oy (xy.symm ▸ ra)).elim
  · exact (no y hy oy xy).elim
  · exact by'

private theorem realize (F : Finset X) :
    ∃ x, P.L x ∧ x ∉ F ∧ ∀ e ∈ F, M.L e x = P.f e := by
  obtain ⟨x,l,all⟩ := P.frequent F
  refine ⟨x,l,fun mem ↦ ?_,all⟩
  have eq := (all x mem).trans (P.fl x l)
  rw [M.L_self] at eq
  have := P.blue
  omega

/-- An isolated lower point realizing the middle column on E. -/
def Frame.Clean (x : X) :=
  P.L x ∧ x ∉ E ∧ (∀ y, P.L y → ¬ Red (M.L x y)) ∧
    ∀ e ∈ E, M.L e x = P.f e

variable (avail : ∀ F : Finset X, ∃ x : X, Frame.Clean M P F x)

include avail in
private theorem cleanPoint : ∃ x, Frame.Clean M P E x ∧ Both M P E x := by
  classical
  have fin : Set.Finite {x | Frame.Clean M P E x ∧ ¬ Both M P E x} := by
    apply finiteSide M E _ P.wall
    rintro x ⟨cx,miss⟩
    unfold Both at miss
    push Not at miss
    obtain ⟨d,rd,n⟩ := miss
    refine ⟨d,rd,fun y xy ↦ or_iff_not_imp_left.mpr fun oy ↦ ?_⟩
    exact ((P.cover y).resolve_left (fun l ↦ cx.2.2.1 y l (xy.symm ▸ rd))).resolve_left
      (fun h ↦ n y h oy xy)
  obtain ⟨x,l,out,iso,all⟩ := avail (E ∪ fin.toFinset)
  rw [Finset.mem_union,not_or] at out
  have c : Frame.Clean M P E x := ⟨l,out.1,iso,fun e he ↦ all e (Finset.mem_union_left _ he)⟩
  exact ⟨x,c,Classical.byContradiction fun n ↦ out.2 (fin.mem_toFinset.mpr ⟨c,n⟩)⟩

include wall in
private theorem noSandwich {x p z : X} (cx : Frame.Clean M P E x)
    (wp : P.W p) (op : p ∉ E) (wz : P.W z) (oz : z ∉ E)
    (xp : M.L x p = P.b) (pz : M.L p z = P.b)
    (xz : Red (M.L x z)) (diff : M.L x z ≠ P.f p) : False := by
  classical
  have blue := P.blue
  have before (t) (wt : P.W t) (tx : M.L t x = P.b) : t ∉ E := by
    intro et
    have eq := cx.2.2.2 t et
    have r := P.fw t wt
    unfold Red at r
    omega
  have matching (t) (wt : P.W t) (xt : M.L x t = M.L x z) : ¬ Red (M.L t p) := by
    intro r
    have et : t ∈ E := Classical.byContradiction fun ot ↦
      wall wt wp ot op r
    -- A red edge inside W has opposite signs in the limit column.
    obtain ⟨y,_,fy⟩ := P.frequent {t,p}
    have ne : P.f t ≠ P.f p := fun e ↦ sameRed M
      (by rw [fy t (by simp)]; exact P.fw t wt)
      ((fy t (by simp)).trans (e.trans (fy p (by simp)).symm)) r
    have tx := cx.2.2.2 t et
    have back := M.L_conv sound.lawful x t
    rw [xt] at back
    have rp := P.fw p wp
    unfold Red at rp
    rcases xz with e | e <;> rw [e] at back
    · change M.L t x = 2 at back
      omega
    · change M.L t x = 1 at back
      omega
  obtain ⟨_,q,wq,qx,r⟩ := sandwichAt M blue P.cover P.cut cx.1 xp xz
    (fun t l eq ↦ cx.2.2.1 t l (eq.symm ▸ xz)) rfl pz
    (fun t wt tx ↦ wall wt wp (before t wt tx) op) matching
  exact wall wz wq oz (before q wq qx) r

/-- Every sign at x in the lower class has at least two upper contacts
when x realizes the column on E and sees no red inside L. Pass back from
the first upper contact through W, then use a missing sign in W. -/
private theorem secondUpper {x v : X} (cx : Frame.Clean M P E x) (hv : P.H v)
    (r : Red (M.L x v)) : ∃ t, P.H t ∧ v ≠ t ∧ M.L x t = M.L x v := by
  have blue := P.blue
  obtain ⟨y,vy,yx⟩ := middle M blue (reverseRed M r)
  have wy := ((P.cover y).resolve_left (fun l ↦ P.cut v y hv l vy)).resolve_left
    (fun h ↦ P.cut y x h cx.1 yx)
  obtain ⟨t,xt,nw,yt⟩ := outsideBlock M P.wall wy
    (show M.L x y = 3 ∨ M.L x y = 4 by rw [flip M blue yx]; omega) r
  refine ⟨t,((P.cover t).resolve_left (fun l ↦ cx.2.2.1 t l (xt.symm ▸ r))).resolve_right nw,
    ?_,xt⟩
  rintro rfl
  rw [flip M blue vy] at yt
  unfold Red at yt
  omega

private structure Pair (x u v : X) : Prop where
  wu : P.W u
  ou : u ∉ E
  both : Both M P E u
  hv : P.H v
  ov : v ∉ E
  xu : Red (M.L x u)
  xv : M.L x v = M.L x u
  uv : M.L u v = P.b
  extra : ∃ t, P.H t ∧ v ≠ t ∧ M.L x t = M.L x u ∧ M.L u t = P.b

include wall in
private theorem pairs {x : X} (cx : Frame.Clean M P E x) (both : Both M P E x) :
    ∃ u v U V, Pair M P E x u v ∧ Pair M P E x U V ∧
      M.L x u ≠ M.L x U ∧ M.L u U = P.b := by
  classical
  have blue := P.blue
  have fin := contacts M P E wall P.low (by intro t; rcases P.cover t with l | h | w <;> tauto)
  have pick (a) (ra : Red a) : ∃ u v, Pair M P E x u v ∧ M.L x u = a := by
    obtain ⟨v,hv,ov,xv⟩ := both a ra
    obtain ⟨t,ht,ne,xt⟩ := secondUpper M P E cx hv (xv.symm ▸ ra)
    obtain ⟨y,ly,_,fy⟩ := realize M P (insert x (insert v (insert t (E ∪ fin.toFinset))))
    have xy := (fy x (by simp)).trans (P.fl x cx.1)
    have vy := (fy v (by simp)).trans (P.fh v hv)
    have yv : M.L y v = P.b := by
      rw [M.L_conv sound.lawful v y,vy]
      rcases blue with e | e <;> rw [e] <;> decide
    have yt : M.L y t = P.b := by
      rw [M.L_conv sound.lawful t y,(fy t (by simp)).trans (P.fh t ht)]
      rcases blue with e | e <;> rw [e] <;> decide
    obtain ⟨u,xu,uy⟩ := M.wit x y a P.b (by unfold Red at ra; change a < 5; omega)
      (by change P.b < 5; omega) (by
        rw [xy]
        rcases blue with e | e <;> rcases ra with rfl | rfl <;> rw [e] <;> decide)
    have wu := ((P.cover u).resolve_left
      (fun l ↦ cx.2.2.1 u l (xu.symm ▸ ra))).resolve_left (fun h ↦ P.cut u y h ly uy)
    have out : u ∉ E ∪ fin.toFinset := by
      intro mem
      have eq := fy u (by simp [mem])
      have r := P.fw u wu
      unfold Red at r
      omega
    rw [Finset.mem_union,not_or] at out
    have b : Both M P E u := Classical.byContradiction fun no ↦
      out.2 (fin.mem_toFinset.mpr ⟨wu,out.1,no⟩)
    exact ⟨u,v,⟨wu,out.1,b,hv,ov,xu.symm ▸ ra,xv.trans xu.symm,
      step M blue uy yv (comparable M ra xu xv),t,ht,ne,xt.trans (xv.trans xu.symm),
      step M blue uy yt (comparable M ra xu (xt.trans xv))⟩,xu⟩
  obtain ⟨u,v,p,e⟩ := pick 1 (.inl rfl)
  obtain ⟨U,V,q,f⟩ := pick 2 (.inr rfl)
  have nr := wall p.wu q.wu p.ou q.ou
  have ne : M.L u U ≠ 0 := by
    intro h
    rw [(M.eq_zero_iff _ _).mp h] at e
    omega
  have lt : M.L u U < 5 := M.lt _ _
  by_cases h : M.L u U = P.b
  · exact ⟨u,v,U,V,p,q,by omega,h⟩
  have back : M.L u U = 7 - P.b := by unfold Red at nr; omega
  refine ⟨U,V,u,v,q,p,by omega,?_⟩
  rw [M.L_conv sound.lawful u U,back]
  rcases blue with e | e <;> rw [e] <;> decide


private theorem fresh {b : ℕ} (blue : b = 3 ∨ b = 4) {F : Finset X} {h : X}
    (top : ∀ z ∈ F, Red (M.L z h) ∨ M.L z h = b) : h ∉ F := by
  intro e
  have t := top h e
  rw [M.L_self] at t
  unfold Red at t
  omega

private theorem opposite {x u v p : X}
    (xu : Red (M.L x u)) (xv : Red (M.L x v)) (diff : M.L x u ≠ M.L x v)
    (up : Red (M.L u p)) (vp : Red (M.L v p)) : ¬ Red (M.L x p) := by
  intro xp
  have left : M.L x u ≠ M.L x p := fun eq ↦ comparable M xu rfl eq.symm up
  have right : M.L x v ≠ M.L x p := fun eq ↦ comparable M xv rfl eq.symm vp
  unfold Red at xu xv xp
  omega

/-- No pair has infinitely many common red neighbours in A. -/
def ThinPairs (A : X → Prop) :=
  ∀ x y, A x → A y → x ≠ y → Set.Finite {z | A z ∧ Red (M.L x z) ∧ Red (M.L y z)}

variable (few : IndependentOff M E P.H ∨ ThinPairs M P.H)

open Filter

include few in
private theorem fewHits {f : Filter (Finset X)} [f.NeBot]
    (large : ∀ F, ∀ᶠ D in f, F ⊆ (D : Finset X))
    (z : Finset X → X) (fresh : ∀ D, z D ∉ D) :
    Set.Finite {x | P.H x ∧ ∀ᶠ D in f, P.H (z D) ∧ Red (M.L x (z D))} := by
  classical
  rcases few with ind | sparse
  · apply E.finite_toSet.subset
    rintro x ⟨hx,hit⟩
    obtain ⟨D,sub,hz,r⟩ := ((large E).and hit).exists
    exact of_not_not fun out ↦ ind hx hz out (fun e ↦ fresh D (sub e)) r
  apply Set.Subsingleton.finite
  rintro x ⟨hx,rx⟩ y ⟨hy,ry⟩
  by_contra ne
  have fin := sparse x y hx hy ne
  obtain ⟨D,sub,⟨hz,a⟩,_,b⟩ := ((large fin.toFinset).and (rx.and ry)).exists
  exact fresh D (sub (fin.mem_toFinset.mpr ⟨hz,a,b⟩))

include wall few avail in
/-- If h is upper and l is low over a large enough test, the return
point p cannot be upper too. The order is oriented by the frame. -/
private theorem noUpper :
    ∃ F : Finset X, ∀ h p l, P.H h → P.H p → M.L h p = P.b → M.L p l = P.b →
      (∀ t ∈ F, Red (M.L t h) ∨ M.L t h = P.b) →
      (∀ t ∈ F, Red (M.L t l) ∨ M.L t l = 7 - P.b) → False := by
  classical
  by_contra! no
  choose h p l hh ph hp pl hi lo _ using no
  have blue := P.blue
  have dual : 7 - P.b = 3 ∨ 7 - P.b = 4 := by omega
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have large (F : Finset X) : ∀ᶠ D in f, F ⊆ D :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  have oh (D) := fresh M blue (hi D)
  have ol (D) := fresh M dual (lo D)
  have op (D) : p D ∉ D := by
    intro e
    have t := hi D _ e
    rw [flip M blue (hp D)] at t
    unfold Red at t
    omega
  have small (z) (a : ∀ D, z D ∉ D) := fewHits M P E few large z a
  let S := E ∪ (small h oh).toFinset ∪ (small p op).toFinset ∪ (small l ol).toFinset
  have sub : E ⊆ S := fun t ht ↦ by simp [S,ht]
  have wall' : IndependentOff M S P.W :=
    fun _ _ a b s t ↦ wall a b (mt (@sub _) s) (mt (@sub _) t)
  obtain ⟨x,cx,both⟩ := cleanPoint M P S avail
  obtain ⟨u,v,w,z,a,b,diff,_⟩ := pairs M P S wall' cx both
  have good {y} (hy : P.H y) (oy : y ∉ S) :
      ∀ᶠ D in f, ¬ Red (M.L y (h D)) ∧ ¬ Red (M.L y (p D)) ∧
        (P.H (l D) → ¬ Red (M.L y (l D))) := by
    have miss (r) (o : ∀ D, r D ∉ D) (s : (small r o).toFinset ⊆ S) :
        ∀ᶠ D in f, ¬ (P.H (r D) ∧ Red (M.L y (r D))) := by
      apply Ultrafilter.frequently_iff_eventually.mp
      apply not_eventually.mp
      intro e
      exact oy (s ((small r o).mem_toFinset.mpr ⟨hy,e⟩))
    have mh := miss h oh (fun t ht ↦ by simp only [S,Finset.mem_union,ht]; tauto)
    have mp := miss p op (fun t ht ↦ by simp only [S,Finset.mem_union,ht]; tauto)
    have ml := miss l ol (fun t ht ↦ by simp only [S,Finset.mem_union,ht]; tauto)
    exact (mh.and (mp.and ml)).mono fun D ⟨i,j,k⟩ ↦
      ⟨fun r ↦ i ⟨hh D,r⟩,fun r ↦ j ⟨ph D,r⟩,fun t r ↦ k ⟨t,r⟩⟩
  obtain ⟨D,inc,⟨vh,vp,vl⟩,zh,zp,_⟩ := ((large ({x,v,z,u,w} ∪ S)).and
    ((good a.hv a.ov).and (good b.hv b.ov))).exists
  have bound {y} (dy : y ∈ D) (yp : M.L y (p D) = P.b) : Red (M.L y (l D)) := by
    by_contra n
    have := (lo D y dy).resolve_left n
    have := step M blue yp (pl D) n
    omega
  have vp' := step M blue ((hi D v (inc (by simp))).resolve_left vh) (hp D) vp
  have zp' := step M blue ((hi D z (inc (by simp))).resolve_left zh) (hp D) zp
  have vr := bound (inc (by simp)) vp'
  have zr := bound (inc (by simp)) zp'
  have wl := ((P.cover (l D)).resolve_left (fun t ↦ P.cut _ _ (ph D) t (pl D))).resolve_left
    (fun t ↦ vl t vr)
  have out : l D ∉ S := fun e ↦ ol D (inc (by simp [e]))
  have below {t} (dt : t ∈ D) (n : ¬ Red (M.L t (l D))) : M.L (l D) t = P.b := by
    rw [flip M dual ((lo D t dt).resolve_left n)]
    omega
  have up := diagonal M blue a.uv vp' (pl D)
    (below (inc (by simp)) (wall' a.wu wl a.ou out))
  have wp := diagonal M blue b.uv zp' (pl D)
    (below (inc (by simp)) (wall' b.wu wl b.ou out))
  have nx := opposite M (a.xv.symm ▸ a.xu : Red (M.L x v))
    (b.xv.symm ▸ b.xu : Red (M.L x z)) (by rw [a.xv,b.xv]; exact diff) vr zr
  exact P.cut _ _ (ph D) cx.1 (step M blue (pl D) (below (inc (by simp)) nx)
    (fun r ↦ opposite M a.xu b.xu diff up wp (reverseRed M r)))

include few in
private theorem Pair.test {x u v : X} (a : Pair M P E x u v) :
    ∃ F : Finset X, ∀ h, P.H h → (∀ t ∈ F, Red (M.L t h) ∨ M.L t h = P.b) →
      ∃ y ∈ F, M.L x y = M.L x u ∧ M.L u y = P.b ∧ M.L y h = P.b := by
  classical
  rcases few with high | sparse
  · refine ⟨insert v E,fun h hh hi ↦ ⟨v,by simp,a.xv,a.uv,?_⟩⟩
    exact (hi v (by simp)).resolve_left (high a.hv hh a.ov
      (fun e ↦ fresh M P.blue hi (by simp [e])))
  obtain ⟨t,ht,ne,xt,ut⟩ := a.extra
  have fin := sparse v t a.hv ht ne
  refine ⟨insert v (insert t fin.toFinset),fun h hh hi ↦ ?_⟩
  rcases hi v (by simp) with r | e
  · refine ⟨t,by simp,xt,ut,(hi t (by simp)).resolve_left (fun s ↦ ?_)⟩
    exact fresh M P.blue hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (fin.mem_toFinset.mpr ⟨hh,r,s⟩)))
  · exact ⟨v,by simp,a.xv,a.uv,e⟩

include wall few avail in
private theorem noIsolatedLimit : False := by
  classical
  have blue := P.blue
  have dual : 7 - P.b = 3 ∨ 7 - P.b = 4 := by omega
  obtain ⟨x,cx,both⟩ := cleanPoint M P E avail
  obtain ⟨u,v,U,V,a,c,diff,uu⟩ := pairs M P E wall cx both
  have ux := reverseRed M a.xu
  obtain ⟨t,ht,_,ut⟩ := a.both _ ux
  obtain ⟨B,exclude⟩ := noUpper M P E wall avail few
  obtain ⟨C,left⟩ := Pair.test M P E few a
  obtain ⟨D,right⟩ := Pair.test M P E few c
  let G := ({t,x,u} : Finset X) ∪ E ∪ B ∪ C ∪ D
  have out {z} (oz : z ∉ G) : z ∉ E := fun e ↦ oz (by simp [G,e])
  obtain ⟨h,uh,top⟩ := extreme M ux blue u G
  have oh := out (fresh M blue top)
  have th := (top t (by simp [G])).resolve_left (comparable M ux ut uh)
  have hh : P.H h := ((P.cover h).resolve_left (fun l ↦ P.cut t h ht l th)).resolve_right
    (fun w ↦ wall a.wu w a.ou oh (uh.symm ▸ ux))
  have xh := (top x (by simp [G])).resolve_left (comparable M ux rfl uh)
  have hu := reverseRed M (x := u) (y := h) (uh.symm ▸ ux)
  obtain ⟨l,hl,bot⟩ := extreme M hu dual h G
  have ul := (bot u (by simp [G])).resolve_left (comparable M hu rfl hl)
  have lu : M.L l u = P.b := by rw [flip M dual ul]; omega
  obtain ⟨p,hp,pl⟩ := middle M blue (x := h) (y := l) (hl.symm ▸ hu)
  have op : p ∉ E := by
    apply out
    intro e
    have t := top p e
    rw [flip M blue hp] at t
    unfold Red at t
    omega
  have wp := ((P.cover p).resolve_left (fun r ↦ P.cut h p hh r hp)).resolve_left
    (fun r ↦ exclude h p l hh r hp pl (fun y e ↦ top y (by simp [G,e]))
      (fun y e ↦ bot y (by simp [G,e])))
  have pu := step M blue pl lu (wall wp a.wu op a.ou)
  have pu' := step M blue pu uu (wall wp c.wu op c.ou)
  obtain ⟨y,_,xy,uy,yh⟩ := left h hh (fun z e ↦ top z (by simp [G,e]))
  obtain ⟨z,_,xz,uz,zh⟩ := right h hh (fun z e ↦ top z (by simp [G,e]))
  have yp := diagonal M blue yh hp pu uy
  have zp := diagonal M blue zh hp pu' uz
  have xp := step M blue xh hp (opposite M (xy.symm ▸ a.xu : Red (M.L x y))
    (xz.symm ▸ c.xu : Red (M.L x z)) (by rw [xy,xz]; exact diff) yp zp)
  by_cases e : M.L x u = P.f p
  · exact noSandwich M P E wall cx wp op c.wu c.ou xp pu' c.xu (fun h ↦ diff (e.trans h.symm))
  · exact noSandwich M P E wall cx wp op a.wu a.ou xp pu a.xu e

include wall few in
/-- Once a lower point realizes enough of the middle column, it has a
red neighbour inside L. The neighbour can be forced outside a given test. -/
theorem Frame.contactTest (T : Finset X) :
    ∃ F : Finset X, T ⊆ F ∧ ∀ x, P.L x → (∀ t ∈ F, M.L t x = P.f t) →
      ∃ y ∉ T, P.L y ∧ Red (M.L x y) := by
  classical
  by_contra! no
  refine noIsolatedLimit M P E wall ?_ few
  intro F
  obtain ⟨x,l,eq,miss⟩ := no (T ∪ F) Finset.subset_union_left
  have blue := P.blue
  have out : x ∉ F := by
    intro e
    have h := (eq x (by simp [e])).trans (P.fl x l)
    rw [M.L_self] at h
    omega
  refine ⟨x,l,out,fun y ly r ↦ ?_,fun t e ↦ eq t (by simp [e])⟩
  have ty : y ∈ T := of_not_not fun n ↦ miss y n ly r
  have h := (eq y (by simp [ty])).trans (P.fl y ly)
  have t := reverseRed M r
  unfold Red at t
  omega

include wall few in
/-- A lower matching with one endpoint per edge realizing any prescribed
finite part of the middle column. Each such endpoint also lies above
both endpoints of every earlier edge, in the frame orientation. -/
theorem Frame.orderedLower (T : Finset X) :
    ∃ f : ℕ → X × X, (∀ i, P.L (f i).1 ∧ P.L (f i).2 ∧
      (f i).1 ∉ T ∧ (f i).2 ∉ T ∧ Red (M.L (f i).1 (f i).2) ∧
      ∀ t ∈ T, M.L t (f i).1 = P.f t) ∧
      ∀ i j, i < j → M.L (f i).1 (f j).1 = P.b ∧ M.L (f i).2 (f j).1 = P.b ∧
        (f i).1 ≠ (f j).2 ∧ (f i).2 ≠ (f j).2 := by
  classical
  apply exists_seq_of_forall_finset_exists
    (fun p : X × X ↦ P.L p.1 ∧ P.L p.2 ∧ p.1 ∉ T ∧ p.2 ∉ T ∧ Red (M.L p.1 p.2) ∧
      ∀ t ∈ T, M.L t p.1 = P.f t)
    (fun p q ↦ M.L p.1 q.1 = P.b ∧ M.L p.2 q.1 = P.b ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.2)
  intro s old
  let G := T ∪ s.image Prod.fst ∪ s.image Prod.snd
  obtain ⟨F,sub,test⟩ := Frame.contactTest M P E wall few G
  obtain ⟨x,l,o,eq⟩ := realize M P F
  obtain ⟨y,oy,ly,r⟩ := test x l eq
  have inc : T ⊆ G := fun z hz ↦ by simp [G,hz]
  refine ⟨(x,y),⟨l,ly,fun e ↦ o (sub (inc e)),fun e ↦ oy (inc e),r,
    fun t e ↦ eq t (sub (inc e))⟩,fun p hp ↦ ?_⟩
  have earlier {t} (lt : P.L t) (gt : t ∈ G) : M.L t x = P.b ∧ t ≠ y :=
    ⟨(eq t (sub gt)).trans (P.fl t lt),fun e ↦ oy (e ▸ gt)⟩
  have a := earlier (old p hp).1 (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem Prod.fst hp)))
  have b := earlier (old p hp).2.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp))
  exact ⟨a.1,b.1,a.2,b.2⟩

include low wall few in
/-- If both the lower class and the separator have finite red vertex
covers, two upper points have infinitely many common upper neighbours.
The upper edges also have no finite vertex cover. -/
theorem twoSideObstruction : False := by
  obtain ⟨F,sub,test⟩ := Frame.contactTest M P E wall few E
  obtain ⟨x,l,out,eq⟩ := realize M P F
  obtain ⟨y,oy,ly,r⟩ := test x l eq
  exact low l ly (fun e ↦ out (sub e)) oy r

include low high wall in
/-- In every frame, some class has a red edge avoiding any given finite set. -/
theorem frameObstruction : False :=
  twoSideObstruction M P E low wall (.inl high)

/-- A single class works for all finite forbidden sets. -/
theorem matchingClass (P : Frame M) :
    ∃ A : X → Prop, (A = P.L ∨ A = P.H ∨ A = P.W) ∧
      Rich M A ∧ ∀ F : Finset X, ¬ IndependentOff M F A := by
  classical
  by_contra no
  have cover (A : X → Prop) (r : Rich M A) (e : A = P.L ∨ A = P.H ∨ A = P.W) :
      ∃ F, IndependentOff M F A :=
    Classical.byContradiction fun n ↦ no ⟨A,e,r,fun F h ↦ n ⟨F,h⟩⟩
  obtain ⟨L,l⟩ := cover P.L P.richL (.inl rfl)
  obtain ⟨H,h⟩ := cover P.H P.richH (.inr (.inl rfl))
  obtain ⟨W,w⟩ := cover P.W P.richW (.inr (.inr rfl))
  let G := L ∪ H ∪ W
  exact frameObstruction M P G
    (fun _ _ a b x y ↦ l a b (fun e ↦ x (by simp [G,e])) (fun e ↦ y (by simp [G,e])))
    (fun _ _ a b x y ↦ h a b (fun e ↦ x (by simp [G,e])) (fun e ↦ y (by simp [G,e])))
    (fun _ _ a b x y ↦ w a b (fun e ↦ x (by simp [G,e])) (fun e ↦ y (by simp [G,e])))

/-- Choose an infinite matching in a class with no finite red vertex cover. -/
theorem matching {A : X → Prop}
    (edges : ∀ F : Finset X, ¬ IndependentOff M F A) :
    ∃ f : ℕ → X × X, (∀ i, (f i).1 ∉ E ∧ (f i).2 ∉ E ∧ M.L (f i).1 (f i).2 = 1 ∧
        A (f i).1 ∧ A (f i).2) ∧
      Pairwise (fun i j ↦ Disjoint ({(f i).1,(f i).2} : Set X) {(f j).1,(f j).2}) := by
  classical
  let good (p : X × X) := p.1 ∉ E ∧ p.2 ∉ E ∧ M.L p.1 p.2 = 1 ∧ A p.1 ∧ A p.2
  let ends (p : X × X) : Set X := {p.1,p.2}
  let sep (p q : X × X) := Disjoint (ends p) (ends q)
  have : Std.Symm sep := ⟨fun _ _ h ↦ Disjoint.symm h⟩
  have more (F : Finset (X × X)) (_ : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, sep p q := by
    let G := E ∪ F.image Prod.fst ∪ F.image Prod.snd
    have n := edges G
    unfold IndependentOff at n
    push Not at n
    obtain ⟨x,y,ax,ay,ox,oy,r⟩ := n
    have fresh {z} (oz : z ∉ G) (p) (hp : p ∈ F) : z ∉ ends p := by
      rintro (rfl | e)
      · exact oz (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem Prod.fst hp)))
      · change z = p.2 at e
        exact oz (Finset.mem_union_right _ (e.symm ▸ Finset.mem_image_of_mem Prod.snd hp))
    have away {z} (oz : z ∉ G) : z ∉ E := fun e ↦ oz (by simp [G,e])
    rcases r with xy | xy
    · refine ⟨(x,y),⟨away ox,away oy,xy,ax,ay⟩,fun p hp ↦ Set.disjoint_left.mpr ?_⟩
      rintro z hz (rfl | e)
      · exact fresh ox p hp hz
      · exact fresh oy p hp ((show z = y from e) ▸ hz)
    · have yx : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,xy]; decide
      refine ⟨(y,x),⟨away oy,away ox,yx,ay,ax⟩,fun p hp ↦ Set.disjoint_left.mpr ?_⟩
      rintro z hz (rfl | e)
      · exact fresh oy p hp hz
      · exact fresh ox p hp ((show z = x from e) ▸ hz)
  exact exists_seq_of_forall_finset_exists' good sep more

/-- Every finite selection of T has arbitrarily fresh common red
neighbours inside A. -/
def RichIn (T A : X → Prop) :=
  ∀ F : Finset X, ∃ y ∉ F, A y ∧ ∀ x ∈ F, T x → Red (M.L x y)

/-- All endpoints and common pages may be confined to prescribed sets. -/
theorem matchingIn {A Z : X → Prop} (edges : ∀ F : Finset X, ¬ IndependentOff M F A)
    (rich : RichIn M A Z) :
    ∃ f : ℕ → X × X, (∀ i, (f i).1 ∉ E ∧ (f i).2 ∉ E ∧ M.L (f i).1 (f i).2 = 1 ∧
        A (f i).1 ∧ A (f i).2) ∧
      Pairwise (fun i j ↦ Disjoint ({(f i).1,(f i).2} : Set X) {(f j).1,(f j).2}) ∧
      ∀ J : Finset ℕ, Set.Infinite {z | Z z ∧ ∀ i ∈ J, M.L (f i).2 z = 1 ∧ M.L z (f i).1 = 1} := by
  classical
  obtain ⟨f,hf,hs⟩ := matching M E edges
  refine ⟨f,hf,hs,fun J fin ↦ ?_⟩
  let G := fin.toFinset ∪ J.image (fun i ↦ (f i).1) ∪ J.image (fun i ↦ (f i).2)
  obtain ⟨z,oz,hz,red⟩ := rich G
  apply oz
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply fin.mem_toFinset.mpr
  refine ⟨hz,fun i hi ↦ ?_⟩
  have mx : (f i).1 ∈ G := Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ hi))
  have my : (f i).2 ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  obtain ⟨_,_,xy,ax,ay⟩ := hf i
  exact redTriangle M xy (red _ mx ax) (red _ my ay)

/-- An infinite matching whose every finite subfamily admits infinitely many
common cyclic completers. The edges can all be taken outside E. -/
theorem disjointBooks [Nonempty X] :
    ∃ f : ℕ → X × X, (∀ i, (f i).1 ∉ E ∧ (f i).2 ∉ E ∧ M.L (f i).1 (f i).2 = 1) ∧
      Pairwise (fun i j ↦ Disjoint ({(f i).1,(f i).2} : Set X) {(f j).1,(f j).2}) ∧
      ∀ J : Finset ℕ, Set.Infinite {z | ∀ i ∈ J, M.L (f i).2 z = 1 ∧ M.L z (f i).1 = 1} := by
  classical
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w spec pins using returns M root (Or.inl rfl) (Or.inl rfl)
  obtain ⟨P,_⟩ := frameOfReturns M l h w spec
  obtain ⟨A,_,rich,edges⟩ := matchingClass M P
  have all : RichIn M A (fun _ ↦ True) := by
    intro F
    obtain ⟨z,o,r⟩ := rich F
    exact ⟨z,o,trivial,r⟩
  obtain ⟨f,hf,hs,common⟩ := matchingIn M E edges all
  refine ⟨f,fun i ↦ ⟨(hf i).1,(hf i).2.1,(hf i).2.2.1⟩,hs,fun J ↦ ?_⟩
  simpa using common J

/-- The infinite matching and common completers on the catalog algebra. -/
theorem catalogDisjointBooks {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    ∃ f : ℕ → X × X, (∀ i, (f i).1 ∉ E ∧ (f i).2 ∉ E ∧ R.L (f i).1 (f i).2 = 1) ∧
      Pairwise (fun i j ↦ Disjoint ({(f i).1,(f i).2} : Set X) {(f j).1,(f j).2}) ∧
      ∀ J : Finset ℕ, Set.Infinite {z | ∀ i ∈ J, R.L (f i).2 z = 1 ∧ R.L z (f i).1 = 1} := by
  have : Nonempty X := ⟨root⟩
  exact disjointBooks (sound.repOfNetwork sat) E


private theorem centre {F : Finset X} {l h w : X} (r : Return M F l h w)
    (eq : ∀ x ∈ F, M.L x w = P.f x) {A : X → Prop}
    (choice : A = P.L ∨ A = P.H ∨ A = P.W) :
    ∃ z, (z = l ∨ z = h ∨ z = w) ∧ ∀ x ∈ F, A x → Red (M.L x z) := by
  have blue := P.blue
  have side {B : X → Prop} (i : ℕ) (label : ∀ x, B x → P.f x = i)
      (e : i = 3 ∨ i = 4) :
      ∃ z, (z = l ∨ z = h ∨ z = w) ∧ ∀ x ∈ F, B x → Red (M.L x z) := by
    rcases e with rfl | rfl
    · refine ⟨l,.inl rfl,fun x fx bx ↦ ?_⟩
      by_contra nr
      have t := step M (.inl rfl) ((eq x fx).trans (label x bx)) r.down nr
      have := (r.low x fx).resolve_left nr
      omega
    · refine ⟨h,.inr (.inl rfl),fun x fx bx ↦ ?_⟩
      by_contra nr
      have t := step M (.inr rfl) ((eq x fx).trans (label x bx)) (flip M (.inl rfl) r.up) nr
      have := (r.high x fx).resolve_left nr
      omega
  rcases choice with rfl | rfl | rfl
  · exact side _ P.fl blue
  · exact side _ P.fh (by omega)
  · exact ⟨w,.inr (.inr rfl),fun x fx wx ↦ by rw [eq x fx]; exact P.fw x wx⟩

/-- A single finite test set works for *all* returns over it. One of the
three points completes a matching of size n in the test set outside E.
The matching itself admits infinitely many common completers. -/
theorem matchingTest [Nonempty X] (n : ℕ) :
    ∃ F : Finset X, E ⊆ F ∧ ∀ l h w, Return M F l h w →
      ∃ (z : X) (g : Fin n → X × X), (z = l ∨ z = h ∨ z = w) ∧
        (∀ i, (g i).1 ∈ F ∧ (g i).2 ∈ F ∧ (g i).1 ∉ E ∧ (g i).2 ∉ E ∧
          M.L (g i).1 (g i).2 = 1 ∧ M.L (g i).2 z = 1 ∧ M.L z (g i).1 = 1) ∧
        Pairwise (fun i j ↦ Disjoint ({(g i).1,(g i).2} : Set X) {(g j).1,(g j).2}) ∧
        Set.Infinite {y | ∀ i, M.L (g i).2 y = 1 ∧ M.L y (g i).1 = 1} := by
  classical
  by_contra no
  push Not at no
  choose l h w spec bad using fun D : Finset X ↦ no (E ∪ D) Finset.subset_union_left
  have ret (D) : Return M D (l D) (h D) (w D) := by
    have r := spec D
    exact ⟨r.edge,r.up,r.down,fun x e ↦ r.low x (Finset.mem_union_right _ e),
      fun x e ↦ r.high x (Finset.mem_union_right _ e)⟩
  obtain ⟨P,hit⟩ := frameOfReturns M l h w ret
  obtain ⟨A,choice,rich,edges⟩ := matchingClass M P
  obtain ⟨f,hf,hs⟩ := matching M E edges
  let g (i : Fin n) := f i.val
  let F := Finset.univ.image (fun i ↦ (g i).1) ∪ Finset.univ.image (fun i ↦ (g i).2)
  have left (i) : (g i).1 ∈ F := Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have right (i) : (g i).2 ∈ F := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨D,sub,eq⟩ := hit F
  have small : Return M F (l D) (h D) (w D) :=
    ⟨(ret D).edge,(ret D).up,(ret D).down,fun x e ↦ (ret D).low x (sub e),
      fun x e ↦ (ret D).high x (sub e)⟩
  obtain ⟨z,whereZ,red⟩ := centre M P small eq choice
  refine (show Set.Infinite {y | ∀ i, M.L (g i).2 y = 1 ∧ M.L y (g i).1 = 1} from ?_)
    (bad D z g whereZ ?_ ?_)
  rotate_left
  · intro i
    obtain ⟨x,y,xy,ax,ay⟩ := hf i.val
    exact ⟨Finset.mem_union_right _ (sub (left i)),Finset.mem_union_right _ (sub (right i)),
      x,y,xy,redTriangle M xy (red _ (left i) ax) (red _ (right i) ay)⟩
  · exact fun _ _ ne ↦ hs (mt Fin.ext ne)
  · intro fin
    obtain ⟨y,oy,all⟩ := rich (F ∪ fin.toFinset)
    apply oy
    apply Finset.mem_union_right
    apply fin.mem_toFinset.mpr
    intro i
    obtain ⟨_,_,xy,ax,ay⟩ := hf i.val
    exact redTriangle M xy (all _ (Finset.mem_union_left _ (left i)) ax)
      (all _ (Finset.mem_union_left _ (right i)) ay)

end RACatalog.S0N2.RA79
