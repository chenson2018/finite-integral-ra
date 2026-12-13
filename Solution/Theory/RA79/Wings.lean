/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Translation
import Mathlib.Tactic.Abel

/-!
# Translations of a recurrent separator in 79₈₃

Split the wall according to which red direction is absent within it.
An isolated vertex belongs to both parts. For any l on the lower side
and h on the upper side, translation by l-h takes one of these parts
entirely into the upper side. Translation by h-l takes one of them
into the lower side.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Recurrent

variable {X : Type*} [AddCommGroup X] {M : code.Rep X}
  (P : Recurrent M) (tr : TranslationInvariant M)

/-- Points of the wall missing sign d within it. -/
def Wing (d : ℕ) (x : X) := P.W x ∧ ∀ y, P.W y → M.L x y ≠ d

def Moves (A : X → Prop) (r : X) (d : ℕ) :=
  Red d ∧ ∀ x, P.Wing d x → A (x + r)

theorem wing {x : X} (w : P.W x) : ∃ d, Red d ∧ P.Wing d x := by
  obtain ⟨d,rd,n⟩ := P.wall _ w
  exact ⟨d,rd,w,n⟩

theorem otherWing {x y : X} (wx : P.W x) (wy : P.W y) (xy : Red (M.L x y)) :
    P.Wing (M.L x y) y := by
  obtain ⟨d,rd,w,n⟩ := P.wing wy
  have neq := n x wx
  have opp : M.L y x = 3 - M.L x y := by
    rw [M.L_conv sound.lawful x y]
    rcases xy with e | e <;> rw [e] <;> rfl
  unfold Red at rd xy
  rwa [show M.L x y = d by omega,Wing, and_iff_right w]

theorem wallEdge : ∃ x y, P.W x ∧ P.W y ∧ M.L x y = 1 := by
  obtain ⟨x,y,wx,wy,r⟩ := separator M P.cover P.low P.high P.cut
  rcases r with e | e
  · exact ⟨x,y,wx,wy,e⟩
  · exact ⟨y,x,wy,wx,by rw [M.L_conv sound.lawful x y,e]; rfl⟩

theorem tips {d} (rd : Red d) :
    ∃ x y, P.Wing d x ∧ P.W y ∧ M.L y x = d := by
  obtain ⟨a,b,wa,wb,e⟩ := P.wallEdge
  have rev : M.L b a = 2 := by rw [M.L_conv sound.lawful a b,e]; rfl
  rcases rd with rfl | rfl
  · exact ⟨b,a,by rw [← e]; exact P.otherWing wa wb (.inl e),wa,e⟩
  · exact ⟨a,b,by rw [← rev]; exact P.otherWing wb wa (.inr rev),wb,rev⟩

theorem wingIndependent {d} (rd : Red d) : Independent M (P.Wing d) := by
  intro x y a b r
  have n := a.2 y b.1
  have m := b.2 x a.1
  rw [M.L_conv sound.lawful x y] at m
  rcases rd with rfl | rfl <;> rcases r with e | e <;>
    first | exact n e | exact m (by rw [e]; rfl)

include tr

private theorem move {u v : X} (upper : Bool)
    (src : if upper then P.H u ∧ P.L v else P.L u ∧ P.H v) :
    ∃ d, P.Moves (if upper then P.H else P.L) (v - u) d := by
  classical
  by_contra! fail
  have bad (d) (rd : Red d) :
      ∃ x, P.Wing d x ∧ ¬ (if upper then P.H else P.L) (x+(v - u)) := by
    by_contra! n
    exact fail d ⟨rd,n⟩
  obtain ⟨x,a,n⟩ := bad 1 (.inl rfl)
  obtain ⟨y,b,m⟩ := bad 2 (.inr rfl)
  obtain ⟨F,f⟩ := P.control (.inl rfl) a.2
  obtain ⟨G,g⟩ := P.control (.inr rfl) b.2
  let blue : ℕ := if upper then 3 else 4
  obtain ⟨t,e,hi⟩ := P.repeats.extremeShift tr {v,x+(v - u),y+(v - u)} (insert u (F ∪ G))
    (show blue = 3 ∨ blue = 4 by unfold blue; split <;> simp)
  have r : Red (M.L u (v + t)) := by
    apply (hi v (by simp) u (by simp)).resolve_right
    have p := e v (by simp)
    cases upper <;> simp only [Bool.false_eq_true,↓reduceIte] at src
    · exact fun q ↦ P.cut _ _ ((P.highEq _).mpr (p.trans ((P.highEq _).mp src.2))) src.1
        (flip M (.inr rfl) q)
    · exact P.cut _ _ src.1 ((P.lowEq _).mpr (p.trans ((P.lowEq _).mp src.2)))
  have hit (w : X) (hw : w = x ∨ w = y) (d : ℕ) (eq : M.L u (v + t) = d)
      (A : Finset X) (inc : A ⊆ F ∪ G)
      (rule : ∀ z, M.L w z = d → (Extreme M A 4 z → P.L z ∧ ¬ P.H z ∧ ¬ P.W z) ∧
        (Extreme M A 3 z → P.H z ∧ ¬ P.L z ∧ ¬ P.W z)) :
      (if upper then P.H else P.L) (w+(v - u)) := by
    have mem : w+(v - u) ∈ ({v,x+(v - u),y+(v - u)} : Finset X) := by
      rcases hw with rfl | rfl <;> simp
    have q := hi _ mem
    have h := e _ mem
    have edge : M.L w (w+(v - u)+t) = d := by
      rw [← tr w _ (u - w),show w+(u - w) = u by abel,
        show w+(v - u)+t+(u - w) = v+t by abel,eq]
    have sub : Extreme M A blue (w+(v - u)+t) :=
      fun z hz ↦ q z (Finset.mem_insert_of_mem (inc hz))
    cases upper
    · exact (P.lowEq _).mpr (h.symm.trans ((P.lowEq _).mp (((rule _ edge).1 sub).1)))
    · exact (P.highEq _).mpr (h.symm.trans ((P.highEq _).mp (((rule _ edge).2 sub).1)))
  rcases r with r | r
  · exact n (hit _ (.inl rfl) 1 r F Finset.subset_union_left f)
  · exact m (hit _ (.inr rfl) 2 r G Finset.subset_union_right g)

theorem moveHigh {l h : X} (ll : P.L l) (hh : P.H h) : ∃ d, P.Moves P.H (l - h) d :=
  P.move tr true ⟨hh,ll⟩

theorem moveLow {l h : X} (ll : P.L l) (hh : P.H h) : ∃ d, P.Moves P.L (h - l) d :=
  P.move tr false ⟨ll,hh⟩

variable (ind : Independent M P.H)
include ind

/-- Reflecting in a nonisolated point of the chosen part gives another
upper point with the same choice of sign. -/
theorem shiftWing {l h x y : X} {d}
    (ll : P.L l) (hh : P.H h) (mv : P.Moves P.H (l - h) d)
    (wx : P.Wing d x) (wy : P.W y) (yx : M.L y x = d) :
    ∀ z, P.Wing d z → P.H (h+(z - x)) := by
  have hx := mv.2 x wx
  obtain ⟨e,re,act⟩ := P.moveHigh tr ll hx
  have same : e = d := by
    by_contra ne
    have wing : P.Wing e y := by
      obtain ⟨a,ra,w,n⟩ := P.wing wy
      have := n x wx.1
      have rd := mv.1
      unfold Red at *
      exact (show a = e by omega) ▸ (show P.Wing a y from ⟨w,n⟩)
    have hy := act y wing
    apply ind _ _ hy hh
    have eq := tr y x (h - x)
    rw [show x+(h - x) = h by abel,yx] at eq
    rw [show y + (l-(x+(l - h))) = y+(h - x) by abel,eq]
    exact mv.1
  intro z wz
  subst e
  rw [show h+(z - x) = z+(l-(x+(l - h))) by abel]
  exact act z wz

/-- A shift preserving the wall membership of both ends of a red
edge preserves membership in H in the forward direction. -/
theorem shiftUpper {a b t : X} (wa : P.W a) (wb : P.W b) (ab : M.L a b = 1)
    (wa' : P.W (a + t)) (wb' : P.W (b + t)) : ∀ h, P.H h → P.H (h + t) := by
  obtain ⟨l,_,ll,_⟩ := P.extremes ∅
  have ba : M.L b a = 2 := by rw [M.L_conv sound.lawful a b,ab]; rfl
  have pair {x y} (wx : P.W x) (wy : P.W y) (wx' : P.W (x + t)) (wy' : P.W (y + t))
      {h} (hh : P.H h) {d} (mv : P.Moves P.H (l - h) d) (yx : M.L y x = d) : P.H (h + t) := by
    have e := (tr y x t).trans yx
    have w : P.Wing d x := yx ▸ P.otherWing wy wx (yx.symm ▸ mv.1)
    have u : P.Wing d (x + t) := e ▸ P.otherWing wy' wx' (e.symm ▸ mv.1)
    simpa only [add_sub_cancel_left] using P.shiftWing tr ind ll hh mv w wy yx _ u
  intro h hh
  obtain ⟨d,mv⟩ := P.moveHigh tr ll hh
  rcases mv.1 with rfl | rfl
  · exact pair wb wa wb' wa' hh mv ab
  · exact pair wa wb wa' wb' hh mv ba

theorem intoWall :
    ∃ r, ∀ h, P.H h → P.W (h + r) := by
  classical
  obtain ⟨a,b,wa,wb,ab⟩ := P.wallEdge
  obtain ⟨t,e,top⟩ := P.repeats.extremeShift tr {a,b} {a} (.inl rfl)
  have same (x) (m : x ∈ ({a,b} : Finset X)) (w : P.W x) :=
    (P.wallEq _).mpr ((e x m).trans ((P.wallEq _).mp w))
  have shift := P.shiftUpper tr ind wa wb ab (same a (by simp) wa) (same b (by simp) wb)
  have ne : 0 ≠ t := by
    rintro rfl
    have q := top a (by simp) a (by simp)
    rw [add_zero,M.L_self] at q
    unfold Red at q
    omega
  obtain ⟨r,zero,pos⟩ := bracket M (.inl rfl) (.inl rfl) ne
  refine ⟨r,fun h hh ↦ ?_⟩
  have hr : M.L h (h + r) = 1 := by
    simpa only [zero_add,add_comm r h] using (tr 0 r h).trans zero
  have fwd : M.L (h + t) (h + r) = 3 := by rw [add_comm h t,add_comm h r,tr,pos]
  exact ((P.cover _).resolve_left (fun v ↦ P.cut _ _ (shift h hh) v fwd)).resolve_left
    (fun v ↦ ind _ _ hh v (.inl hr))

/-- The translate can only meet one of the two kinds of endpoints
in the wall. Isolated wall points admit either choice. -/
theorem intoWing :
    ∃ d r, Red d ∧ ∀ h, P.H h → P.Wing d (h + r) := by
  obtain ⟨r,wall⟩ := P.intoWall tr ind
  by_cases n : ∀ h, P.H h → P.Wing 1 (h + r)
  · exact ⟨1,r,.inl rfl,n⟩
  push Not at n
  obtain ⟨h,hh,miss⟩ := n
  obtain ⟨y,wy,xy⟩ : ∃ y, P.W y ∧ M.L (h + r) y = 1 := by
    by_contra! a
    exact miss ⟨wall _ hh,a⟩
  have yx : M.L y (h + r) = 2 := by rw [M.L_conv sound.lawful _ y,xy]; rfl
  have x2 := P.otherWing wy (wall _ hh) (.inr yx)
  have y1 := P.otherWing (wall _ hh) wy (.inl xy)
  rw [yx] at x2
  rw [xy] at y1
  obtain ⟨l,_,ll,_⟩ := P.extremes ∅
  obtain ⟨d,mv⟩ := P.moveHigh tr ll hh
  refine ⟨2,r,.inr rfl,fun k hk ↦ ⟨wall _ hk,fun z wz kz ↦ ?_⟩⟩
  have zk : M.L z (k + r) = 1 := by rw [M.L_conv sound.lawful _ z,kz]; rfl
  have k1 := P.otherWing wz (wall _ hk) (.inl zk)
  have z2 := P.otherWing (wall _ hk) wz (.inr kz)
  rw [zk] at k1
  rw [kz] at z2
  rcases mv.1 with rfl | rfl
  · have a := P.shiftWing tr ind ll hh mv y1 (wall _ hh) xy _ k1
    apply ind _ _ a hk
    rw [← tr _ _ (y - k),show h+(k+r-y)+(y - k) = h+r by abel,
      show k+(y - k) = y by abel,xy]
    exact .inl rfl
  · have a := P.shiftWing tr ind ll hh mv x2 wy yx _ z2
    apply ind _ _ a hk
    rw [← tr _ _ r,show h+(z-(h + r))+r = z by abel,zk]
    exact .inl rfl

end RACatalog.S0N2.RA79.Recurrent
