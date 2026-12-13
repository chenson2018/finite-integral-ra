/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Dominating
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Independent separators and missing red directions for 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} (M : code.Rep X) {b : ℕ} (blue : b = 3 ∨ b = 4)
    {L H W : X → Prop} (cover : ∀ x, L x ∨ H x ∨ W x)
    (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)

include blue cover cut ind

/-- At a point of the lower side with a blue exit to the independent
separator, both red signs must occur inside the lower side. -/
theorem bothAtExit {x y : X} (lx : L x) (wy : W y) (xy : M.L x y = b)
    {a : ℕ} (ra : Red a) : ∃ z, L z ∧ M.L x z = a := by
  by_contra! miss
  obtain ⟨z,xz,yz⟩ := mixed M blue xy ra
  obtain ⟨wz,p,wp,_,r⟩ := sandwich M blue cover cut lx wy
    (fun t wt ↦ ind t y wt wy) xy ra miss xz yz
  exact ind z p wz wp r

/-- If v on the lower side is red to y in the separator, it has
a predecessor on its own side with a blue exit to the separator. -/
private theorem priorExit {v y : X} (lv : L v) (wy : W y) (r : Red (M.L y v)) :
    ∃ x t, L x ∧ W t ∧ M.L x t = b ∧ M.L x v = b := by
  have val : code.cyc (7-b) b (M.L y v) = true := by
    rcases blue with rfl | rfl <;> rcases r with e | e <;> rw [e] <;> decide
  obtain ⟨i,yi,iv⟩ := M.wit y v (7-b) b (by change 7-b < 5; omega)
    (by change b < 5; omega) val
  by_cases li : L i
  · exact ⟨i,y,li,wy,by rw [flip M (by omega) yi]; omega,iv⟩
  have wi := ((cover i).resolve_left li).resolve_left fun h ↦ cut _ _ h lv iv
  have ne : y ≠ i := fun e ↦ by rw [e,M.L_self] at yi; omega
  -- Match the sign of v at y. This places x before v and outside W.
  obtain ⟨x,yx,ix⟩ := bracket M r (show 7-b = 3 ∨ 7-b = 4 by omega) ne
  have xi : M.L x i = b := by rw [flip M (by omega) ix]; omega
  have xv := step M blue xi iv (comparable M r yx rfl)
  have lx := (cover x).resolve_right fun d ↦ d.elim (fun h ↦ cut _ _ h lv xv)
    (fun w ↦ ind y x wy w (yx.symm ▸ r))
  exact ⟨x,i,lx,wi,xi,xv⟩

/-- Each nonempty side of an independent separator has arbitrarily
fresh vertices with both red signs within that side. -/
theorem manyExits {p y : X} (lp : L p) (wy : W y) (ne : y ≠ p) (E : Finset X) :
    ∃ x ∉ E, L x ∧ (∃ t, W t ∧ M.L x t = b) ∧
      ∀ a, Red a → ∃ z, L z ∧ M.L x z = a := by
  classical
  have opposite : 7-b = 3 ∨ 7-b = 4 := by omega
  obtain ⟨v,yv,pv⟩ := bracket M (.inl rfl) opposite ne
  have vp : M.L v p = b := by rw [flip M opposite pv]; omega
  have lv := (cover v).resolve_right fun d ↦ d.elim (fun h ↦ cut _ _ h lp vp)
    (fun w ↦ ind _ _ wy w (.inl yv))
  obtain ⟨x,t,lx,wt,xt,_⟩ := priorExit M blue cover cut ind lv wy (.inl yv)
  obtain ⟨u,lu,xu⟩ := bothAtExit M blue cover cut ind lx wt xt (.inl rfl)
  obtain ⟨w,lw,xw⟩ := bothAtExit M blue cover cut ind lx wt xt (.inr rfl)
  -- A sufficiently low neighbour of y cannot be on the upper side.
  -- It would see this entire directed path in red.
  let F := insert x (insert u (insert w E))
  obtain ⟨z,yz,low⟩ := extreme M (.inl rfl) opposite y F
  have nz : ¬ H z := by
    intro h
    have hits (s) (ls : L s) (fs : s ∈ F) : Red (M.L s z) :=
      (low s fs).resolve_right fun e ↦ cut z s h ls (by rw [flip M opposite e]; omega)
    obtain ⟨a,ra,miss⟩ := neighbourhood M z x (hits x lx (by simp [F]))
    rcases ra with rfl | rfl
    · exact miss u (hits u lu (by simp [F])) xu
    · exact miss w (hits w lw (by simp [F])) xw
  have lz := (cover z).resolve_right fun d ↦ d.elim nz (fun wz ↦ ind _ _ wy wz (.inl yz))
  obtain ⟨q,i,lq,wi,qi,qz⟩ := priorExit M blue cover cut ind lz wy (.inl yz)
  refine ⟨q,fun eq ↦ ?_,lq,⟨i,wi,qi⟩,fun _ ↦ bothAtExit M blue cover cut ind lq wi qi⟩
  have := low q (by simp [F,eq])
  unfold Red at this
  omega

omit blue cover cut ind

/-- A point without a triangle on this test. -/
def NoPage (F : Finset X) (z : X) :=
  Independent M (fun t ↦ t ∈ F ∧ Red (M.L t z))

/-- A directed red path of length two on the indicated blue side of z.
The centre avoids E and has a blue exit to a red neighbour of z. -/
def ExitPath (E F : Finset X) (b : ℕ) (z : X) :=
  ∃ x ∈ F, x ∉ E ∧ M.L x z = b ∧ (∃ t ∈ F, Red (M.L t z) ∧ M.L x t = b) ∧
    ∀ a, Red a → ∃ u ∈ F, M.L u z = b ∧ M.L x u = a

include blue in
/-- Take a limiting column of points completing no triangle on
increasing finite samples. The column has independent red support. -/
theorem independentLimit [DecidableEq X] (F : Finset X) (z : Finset X → X)
    (out : ∀ D, z D ∉ F ∪ D) (sparse : ∀ D, NoPage M (F ∪ D) (z D)) :
    ∃ f : X → ℕ, (∀ x, f x = b ∨ f x = 7 - b ∨ Red (f x)) ∧
      (∀ x y, f x = 7 - b → f y = b → M.L x y ≠ b) ∧
      Independent M (fun x ↦ Red (f x)) ∧
      ∀ T : Finset X, ∃ D, T ⊆ F ∪ D ∧ ∀ x ∈ T, M.L x (z D) = f x := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have mem (x) : ∀ᶠ D in f, x ∈ F ∪ D :=
    ((eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ s ↦ Finset.mem_union_right _ (s (Finset.mem_singleton_self x))
  let label (x : X) (D : Finset X) : Fin 5 := ⟨M.L x (z D),M.lt _ _⟩
  have pick (x) : ∃ n, ∀ᶠ D in f, label x D = n :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun D ↦ ⟨_,rfl⟩)
  choose c ev using pick
  have eq (x) : ∀ᶠ D in f, M.L x (z D) = (c x).val :=
    (ev x).mono fun _ e ↦ congrArg Fin.val e
  let A (x) := (c x).val = b
  let B (x) := (c x).val = 7-b
  let C (x) := Red (c x).val
  have cov (x) : A x ∨ B x ∨ C x := by
    obtain ⟨D,h,e⟩ := ((mem x).and (eq x)).exists
    have nz : M.L x (z D) ≠ 0 := fun a ↦ out D ((M.eq_zero_iff _ _).mp a ▸ h)
    unfold A B C Red
    omega
  have sep (x y) (hx : B x) (hy : A y) (xy : M.L x y = b) : False := by
    obtain ⟨D,a,d⟩ := ((eq x).and (eq y)).exists
    have xz := a.trans hx
    have u := step M blue xy (d.trans hy) (by unfold Red; omega)
    omega
  have wall : Independent M C := by
    intro x y hx hy
    obtain ⟨D,fx,fy,a,d⟩ := ((mem x).and ((mem y).and ((eq x).and (eq y)))).exists
    exact sparse D x y ⟨fx,a.symm ▸ hx⟩ ⟨fy,d.symm ▸ hy⟩
  have sample (T : Finset X) : ∀ᶠ D in f, ∀ x ∈ T, M.L x (z D) = (c x).val :=
    (eventually_all_finset T).mpr fun x _ ↦ eq x
  refine ⟨fun x ↦ (c x).val,cov,sep,wall,fun T ↦ ?_⟩
  have sub : ∀ᶠ D in f, T ⊆ F ∪ D :=
    ((eventually_ge_atTop T).filter_mono (Ultrafilter.of_le _)).mono fun _ m ↦
      m.trans Finset.subset_union_right
  exact (sub.and (sample T)).exists

include blue in
private theorem testSide [Nonempty X] (E F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z ∉ G, NoPage M G z →
      (∃ p ∈ F, M.L p z = b) → ExitPath M E G b z := by
  classical
  by_contra! no
  choose z out sparse contact bad using fun D : Finset X ↦
    no (F ∪ D) Finset.subset_union_left
  obtain ⟨f,cov,sep,wall,sample⟩ := independentLimit M blue F z out sparse
  let A (x) := f x = b
  let C (x) := Red (f x)
  obtain ⟨D,_,hd⟩ := sample F
  obtain ⟨p,fp,pz⟩ := contact D
  have ap : A p := (hd p fp).symm.trans pz
  obtain ⟨T,_,dom⟩ := dominatingAway M ∅
  obtain ⟨R,_,hr⟩ := sample T
  obtain ⟨y,ty,r⟩ := dom (z R)
  have cy : C y := by unfold C; rw [← hr y ty]; exact reverseRed M r
  have ne : y ≠ p := by
    rintro rfl
    unfold C Red at cy
    unfold A at ap
    omega
  obtain ⟨x,o,ax,⟨t,ct,xt⟩,both⟩ := manyExits M blue cov sep wall ap cy ne E
  obtain ⟨u,au,xu⟩ := both 1 (.inl rfl)
  obtain ⟨v,av,xv⟩ := both 2 (.inr rfl)
  obtain ⟨G,m,agree⟩ := sample {x,t,u,v}
  have mem (s) (i : s ∈ ({x,t,u,v} : Finset X)) := m i
  refine bad G ⟨x,mem x (by simp),o,(agree x (by simp)).trans ax,
    ⟨t,mem t (by simp),(agree t (by simp)).symm ▸ ct,xt⟩,fun a ra ↦ ?_⟩
  rcases ra with rfl | rfl
  · exact ⟨u,mem u (by simp),(agree u (by simp)).trans au,xu⟩
  exact ⟨v,mem v (by simp),(agree v (by simp)).trans av,xv⟩

private theorem enlargeExit {E F G : Finset X} (s : F ⊆ G) {z : X}
    (p : ExitPath M E F b z) : ExitPath M E G b z := by
  obtain ⟨x,h,o,a,⟨t,g,r,e⟩,all⟩ := p
  refine ⟨x,s h,o,a,⟨t,s g,r,e⟩,fun i d ↦ ?_⟩
  obtain ⟨y,f,w⟩ := all i d
  exact ⟨y,s f,w⟩

/-- If a vertex completes no red edge on the enlarged sample, each
blue side represented on the original sample contains a directed red
path of length two on the enlargement, with centre outside E. -/
theorem exitTest [Nonempty X] (E F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ z ∉ G, NoPage M G z →
      ∀ b, b = 3 ∨ b = 4 → (∃ p ∈ F, M.L p z = b) → ExitPath M E G b z := by
  classical
  obtain ⟨A,s,t⟩ := testSide M (.inl rfl) E F
  obtain ⟨B,_,u⟩ := testSide M (.inr rfl) E F
  refine ⟨A ∪ B,s.trans Finset.subset_union_left,fun z out no b blue h ↦ ?_⟩
  have small {D : Finset X} (d : D ⊆ A ∪ B) : NoPage M D z :=
    fun x y a c ↦ no x y ⟨d a.1,a.2⟩ ⟨d c.1,c.2⟩
  rw [Finset.mem_union,not_or] at out
  rcases blue with rfl | rfl
  · exact enlargeExit M Finset.subset_union_left (t z out.1 (small Finset.subset_union_left) h)
  · exact enlargeExit M Finset.subset_union_right (u z out.2 (small Finset.subset_union_right) h)

include blue in
private theorem sidePresent {F : Finset X}
    (test : ∀ A B, Block M A → Block M B →
      ∃ x ∈ F, ∃ y ∈ F, Red (M.L x y) ∧ ¬ A x ∧ ¬ B x ∧ ¬ A y ∧ ¬ B y)
    {z : X} (o : z ∉ F) (no : NoPage M F z) : ∃ p ∈ F, M.L p z = b := by
  by_contra! n
  obtain ⟨h,w,_,_,_,_,cov⟩ := coverAbove M blue z (.inl rfl) F
  obtain ⟨x,fx,y,fy,r,xh,xw,yh,yw⟩ := test _ _ (neighbourhood M h) (neighbourhood M w)
  have hit (p) (fp : p ∈ F) (ph : ¬ Red (M.L p h)) (pw : ¬ Red (M.L p w)) :
      Red (M.L p z) := by
    by_contra nr
    have lt : M.L p z < 5 := M.lt _ _
    have nz : M.L p z ≠ 0 := fun e ↦ o ((M.eq_zero_iff _ _).mp e ▸ fp)
    have := n p fp
    unfold Red at nr
    have pz : M.L p z = 7-b := by omega
    exact (cov p fp (by rw [flip M (by omega) pz]; omega)).elim ph pw
  exact no x y ⟨fx,hit x fx xh xw⟩ ⟨fy,hit y fy yh yw⟩ r

/-- In the six-colour case both sides are forced on one fixed test. -/
theorem twoExits [Nonempty X] (six : ExactPalette M 6) (E : Finset X) :
    ∃ G : Finset X, ∀ z ∉ G, NoPage M G z →
      ExitPath M E G 3 z ∧ ExitPath M E G 4 z := by
  obtain ⟨F,test⟩ := outsideTwo M six
  obtain ⟨G,s,t⟩ := exitTest M E F
  refine ⟨G,fun z oz n ↦ ?_⟩
  have both {d} (b : d = 3 ∨ d = 4) := t z oz n d b (sidePresent M b test (fun h ↦ oz (s h))
    (fun x y a c ↦ n x y ⟨s a.1,a.2⟩ ⟨s c.1,c.2⟩))
  exact ⟨both (.inl rfl),both (.inr rfl)⟩

end RACatalog.S0N2.RA79
