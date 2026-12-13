/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionBound

/-!
# A single cut in the complement of a block

For a point of the deleted block, its role is a missing red sign there.
Each role appearing above some point of the upper side forces the opposite
role arbitrarily low on the lower side, with a prescribed red contact.
-/
@[expose] public section
namespace RACatalog.S0N2.RA79.Deletion

variable {X : Type*} {M : code.Rep X} {b d a : ℕ} {x y z t u v : X}

structure Split (M : code.Rep X) (b : ℕ) where
  A : X → Prop
  C : X → Prop
  D : X → Prop
  k : Blue b
  block : Block M A
  cover : ∀ x, A x ∨ C x ∨ D x
  left : ∀ {x}, C x → ¬ A x
  right : ∀ {x}, D x → ¬ A x
  lo : ∃ x, C x
  hi : ∃ x, D x
  cross : ∀ {x y}, C x → D y → M.L x y = b

namespace Split
variable {S : Split M b}

def swap (S : Split M b) : Split M (7 - b) where
  A := S.A
  C := S.D
  D := S.C
  k := br S.k
  block := S.block
  cover x := (S.cover x).imp id Or.symm
  left := S.right
  right := S.left
  lo := S.hi
  hi := S.lo
  cross p q := flip M S.k (S.cross q p)

def Role (S : Split M b) (x : X) (d : ℕ) :=
  S.A x ∧ Red d ∧ ∀ y, S.A y → M.L x y ≠ d

theorem Role.red (p : S.Role x d) : Red d := p.2.1
theorem Role.miss (p : S.Role x d) (e : M.L x y = d) : ¬ S.A y :=
  fun a ↦ p.2.2 y a e

theorem Role.same (p : S.Role x d) (q : S.Role y d) : ¬ Red (M.L x y) := by
  intro r
  have l := p.2.2 y q.1
  have s := q.2.2 x p.1
  rw [rev r rfl] at s
  have e := p.red
  unfold Red at *
  omega

theorem path (S : Split M b) : ∃ x y z, S.C x ∧ S.C y ∧ S.C z ∧
    M.L x y = 1 ∧ M.L y z = 1 := by
  by_contra! n
  have confined {x} (o : S.C x) : ∃ d, Red d ∧ ∀ y, M.L x y = d → S.A y := by
    have move {y d} (r : Red d) (e : M.L x y = d) (v : ¬ S.A y) : S.C y :=
      ((S.cover y).resolve_left v).resolve_right fun m ↦
        rb r S.k (e.symm.trans (S.cross o m))
    by_cases p : ∃ z, S.C z ∧ M.L z x = 1
    · obtain ⟨z,w,l⟩ := p
      exact ⟨1,.inl rfl,fun y e ↦ by_contra fun v ↦
        n z x y w o (move (.inl rfl) e v) l e⟩
    exact ⟨2,.inr rfl,fun y e ↦ by_contra fun v ↦
      p ⟨y,move (.inr rfl) e v,rev (.inr rfl) e⟩⟩
  obtain ⟨x,o⟩ := S.lo
  obtain ⟨d,r,m⟩ := confined o
  obtain ⟨y,w⟩ := S.hi
  have ne : y ≠ x := by
    rintro rfl
    have k := S.k
    have e := S.cross o w
    rw [M.L_self] at e
    unfold Blue at k
    omega
  obtain ⟨t,_,xt⟩ := bracket M r (br S.k) ne
  rcases S.cover t with p|p|p
  · rcases confinedSupport M S.block r m p with e|e
    · exact S.left o (e.symm ▸ p)
    · exact rb e (br S.k) xt
  · obtain ⟨a,s,g⟩ := confined p
    have eq := confinedCentre M S.block r s m g
    rw [← eq,M.L_self] at xt
    have k := S.k
    unfold Blue at k
    omega
  · have e := S.cross o p
    have k := S.k
    unfold Blue at k
    omega

/-- A low point with any prescribed sign at an upper point lies in the
deleted block and has a blue successor on the lower side. -/
theorem low (o : S.D x) (r : Red a) (F : Finset X) :
    ∃ t c, S.A t ∧ S.C c ∧ M.L t c = b ∧ M.L x t = a ∧
      ∀ y ∈ F, Red (M.L y t) ∨ M.L y t = 7 - b := by
  classical
  obtain ⟨u,v,w,ou,ov,ow,e,f⟩ := S.path
  obtain ⟨t,l,m⟩ := extreme M r (br S.k) x (insert u (insert v (insert w F)))
  simp only [Finset.forall_mem_insert] at m
  obtain ⟨c,p,q⟩ : ∃ c, S.C c ∧ M.L c t = 7 - b := by
    rcases m.1 with h|h
    · rcases m.2.1 with j|j
      · rcases m.2.2.1 with k|k
        · exact (Sum.noPath e f h j k).elim
        · exact ⟨w,ow,k⟩
      · exact ⟨v,ov,j⟩
    · exact ⟨u,ou,h⟩
  refine ⟨t,c,?_,p,(flip M (br S.k) q).trans (bd S.k),l,m.2.2.2⟩
  rcases S.cover t with h|h|h
  · exact h
  · exact (rb (reverseRed M (show Red (M.L x t) from l.symm ▸ r)) S.k (S.cross h o)).elim
  · have k := S.k
    have u := S.cross p h
    unfold Blue at k
    omega

/-- Returning through the lower side forces simultaneous red contacts
with the low point and every upper blue predecessor. -/
theorem bridgeReturn (o : S.D x) (p : S.Role y d) (xy : M.L x y = b)
    (below : ∀ z, S.D z → M.L z t ≠ b) (ty : M.L t y = b) :
    ∃ w l, S.A w ∧ S.C l ∧ M.L y w = b ∧ M.L w l = b ∧ Red (M.L t w) ∧
      ∀ u, S.D u → M.L u y = b → Red (M.L u w) := by
  have ne : y ≠ t := by
    rintro rfl
    have k := S.k
    rw [M.L_self] at ty
    unfold Blue at k
    omega
  obtain ⟨l,yl,tl⟩ := bracket M p.red (br S.k) ne
  have lt := (flip M (br S.k) tl).trans (bd S.k)
  have cl := ((S.cover l).resolve_left (p.miss yl)).resolve_right fun dl ↦
    below _ dl lt
  obtain ⟨w,yw,wl⟩ := middle M S.k (show Red (M.L y l) from yl.symm ▸ p.red)
  have all (u) (du : S.D u) (uy : M.L u y = b) :=
    diagonal M S.k uy yw wl (S.cross cl du)
  have a : S.A w := by
    rcases S.cover w with h|h|h
    · exact h
    · exact (rb (reverseRed M (all x o xy)) S.k (S.cross h o)).elim
    · have e := S.cross cl h
      rw [flip M S.k wl] at e
      have k := S.k
      unfold Blue at k
      omega
  have r := diagonal M S.k ty yw wl lt
  exact ⟨w,l,a,cl,yw,wl,r,all⟩

theorem bridge (o : S.D x) (p : S.Role y d) (xy : M.L x y = b)
    (q : S.Role t d) (v : S.C z) (tz : M.L t z = b) (ty : M.L t y = b) :
    ∃ w, S.A w ∧ M.L w t = d ∧ ∀ u, S.D u → M.L u y = b → Red (M.L u w) := by
  obtain ⟨w,_,a,_,_,_,r,all⟩ := bridgeReturn o p xy (fun _ dl lt ↦ tri S.k lt tz (S.cross v dl)) ty
  have n := q.2.2 w a
  have s := q.red
  exact ⟨w,a,(rev r rfl).trans (by unfold Red at r s; omega),all⟩

theorem force (o : S.D x) (p : S.Role y d) (xy : M.L x y = b)
    (v : S.C z) (tz : M.L t z = b)
    (ty : Red (M.L y t) ∨ M.L y t = 7 - b) (xt : M.L x t = d) : ¬ S.Role t d := by
  intro q
  have yt := ty.resolve_left (p.same q)
  obtain ⟨w,_,wt,all⟩ := bridge o p xy q v tz ((flip M (br S.k) yt).trans (bd S.k))
  exact sameRed M (xt.symm ▸ p.red) (xt.trans wt.symm) (all x o xy)

theorem recurrent (o : S.D x) (p : S.Role y d) (xy : M.L x y = b) (F : Finset X) :
    ∃ t c, S.Role t (3 - d) ∧ S.C c ∧ M.L t c = b ∧ M.L x t = d ∧
      ∀ u ∈ F, Red (M.L u t) ∨ M.L u t = 7 - b := by
  classical
  obtain ⟨t,c,u,v,e,l,m⟩ := low o p.red (insert y F)
  rw [Finset.forall_mem_insert] at m
  have n := force o p xy v e m.1 l
  obtain ⟨a,r,f⟩ := S.block t u
  have s := p.red
  have ne : a ≠ d := fun h ↦ n ⟨u,s,h ▸ f⟩
  exact ⟨t,c,⟨u,rr s,by rw [show 3 - d = a by unfold Red at r s; omega]; exact f⟩,
    v,e,l,m.2⟩

/-- If a red edge in the upper piece points in the missing direction
at a common blue successor, its tail cannot have a successor of the
opposite role in the deleted block. -/
theorem rigid (o : S.D x) (v : S.D z) (p : S.Role y d)
    (xy : M.L x y = b) (zy : M.L z y = b) (xz : M.L x z = d)
    (q : S.Role u (3 - d)) (xu : M.L x u = b) : False := by
  classical
  obtain ⟨t,c,l,w,tc,xt,m⟩ := recurrent o q xu {y}
  rw [rd p.red] at l
  have yt := (m y (by simp)).resolve_left (p.same l)
  obtain ⟨s,_,st,f⟩ := bridge o p xy l w tc ((flip M (br S.k) yt).trans (bd S.k))
  have n := (cyc p.red xz (f x o xy) (f z v zy)).1
  exact comparable M (rr p.red) n xt (show Red (M.L s t) from st.symm ▸ p.red)

/-- All blue successors of an upper point in the deleted block have
the specified role. Applying this to the reversed split treats lower
points and their blue predecessors. -/
def Only (S : Split M b) (d : ℕ) (x : X) :=
  S.D x ∧ ∀ t, S.A t → M.L x t = b → S.Role t d

theorem respond (o : S.D x) (v : S.C y) (r : Red a) :
    ∃ t, S.A t ∧ M.L x t = b ∧ M.L y t = a := by
  have ne : y ≠ x := by
    rintro rfl
    have l := S.cross v o
    rw [M.L_self] at l
    have k := S.k
    unfold Blue at k
    omega
  obtain ⟨t,f,g⟩ := bracket M r S.k ne
  refine ⟨t,?_,g,f⟩
  rcases S.cover t with h|h|h
  · exact h
  · have p := S.cross h o
    rw [flip M S.k g] at p
    have k := S.k
    unfold Blue at k
    omega
  · exact (rb r S.k (f.symm.trans (S.cross v h))).elim

theorem rigidOnly (o : S.D x) (v : S.D z) (p : S.Role y d)
    (xy : M.L x y = b) (zy : M.L z y = b) (xz : M.L x z = d) : S.Only d x := by
  refine ⟨o,fun u m e ↦ ?_⟩
  obtain ⟨a,r,f⟩ := S.block u m
  have n : a ≠ 3 - d := fun eq ↦ rigid o v p xy zy xz
    (u := u) ⟨m,eq ▸ r,eq ▸ f⟩ e
  have s := p.red
  have eq : a = d := by unfold Red at r s; omega
  exact ⟨m,s,eq ▸ f⟩

theorem forcedCross (o : S.D x) (v : S.swap.Only d z)
    (h : S.Role y d) (xy : M.L x y = b) : Red (M.L z y) := by
  obtain ⟨t,u,l,e⟩ := respond (S := S.swap) v.1 o h.red
  have q : S.Role t d := v.2 _ u l
  have tz := (flip M (br S.k) l).trans (bd S.k)
  by_contra n
  have zy := step M S.k (S.cross v.1 o) xy n
  have ty := step M S.k tz zy (q.same h)
  exact force o h xy v.1 tz (.inr (flip M S.k ty)) e q

/-- If the same exclusive role occurs on both sides, its set of
points on either side is independent. -/
theorem independent (o : S.Only d x) :
    Independent M (S.swap.Only d) := by
  intro y z v w l
  obtain ⟨t,u,p,e⟩ := respond o.1 v.1 l
  have m := forcedCross o.1 w (o.2 t u p) p
  exact comparable M l rfl e m

end Split
end RACatalog.S0N2.RA79.Deletion
