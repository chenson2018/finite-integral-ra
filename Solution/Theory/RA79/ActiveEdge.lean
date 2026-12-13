/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ActivePath

/-! # Red edges at a full complement -/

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

theorem Paired.target {u h : X} (r : Red d) (a : Single M L W (7 - b) d u)
    (hj : H j) (bj : Both M H W (7 - b) j) (inc : B j) (uj : M.L u j = d)
    (hh : H h) (uh : M.L u h = d) : Both M H W (7 - b) h := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  by_contra bad
  have ret := (upperIff (br k) swap rc ind disj apart wy lx hh a.1
    (reverseRed M (uh.symm ▸ r))).mp a.2.1
  rw [rev r uh] at ret
  obtain ⟨t,m,ht,f⟩ := turnSign (br k) swap rc ind disj apart wy lx hh
    (rr r) ret bad {u} ∅
  exact pair.noPath k cov cut ind apart disj wy hz lx r a hj bj inc uj hh bad m.1
    (ht.trans (rd r)) ((f u (by simp) a.1 (rev r uh)).trans (rd r))

/-- Split the red edge j → i in both directions. The first split
also meets a chosen lower contact u of j. -/
theorem Paired.noEdge (hj : H j) (out : ¬ A j) (t : Both M H W (7 - b) i) :
    ¬ Red (M.L j i) := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  intro r
  have bj := pair.upper A pair.a j hj out
  obtain ⟨u,m,ju,_⟩ := pair.a.sample j hj out _ r ∅ ∅
  have rep := (upperIff (br k) swap rc ind disj apart wy lx hj m.1
    (show Red (M.L j u) from ju.symm ▸ r)).mpr (bj _ (ju.symm ▸ r))
  have uj := rev r ju
  have ret := (upperIff k cov cut ind apart disj wy hz m.1 hj
    (reverseRed M (ju.symm ▸ r))).mp (pair.a.core j hj out)
  rw [uj] at ret
  obtain ⟨s,_,js,g⟩ := bj _ r
  obtain ⟨w,a,_,top,jw,_,ha,wa,aj,rule⟩ :=
    upperContacts (br k) ind disj r js g {i,u}
  have ia := step M (br k) ((top i (by simp)).resolve_left (comparable M r rfl jw))
    wa (rule i (by simp) t).1
  have na : ¬ Both M H W (7 - b) a := fun f ↦ rb (reverseRed M r) (br k)
    (bothTrans (br k) ind disj t f bj ia aj)
  have uw := (top u (by simp)).resolve_left (comparable M r ju jw)
  have ua : Red (M.L u a) := by_contra fun n ↦ rc u a m.1 ha (step M (br k) uw wa n)
  have ar := reverseRed M ua
  have ra := (upperIff (br k) swap rc ind disj apart wy lx ha m.1 ar).mp rep
  obtain ⟨G,no⟩ := avoidSign (br k) ind disj ar ra
  have s' := reverseRed M r
  obtain ⟨v,gv,vi,e⟩ := splitSign (br k) ind disj s' (t _ s') {j} G
  have jv := (e j (by simp) bj).1 rfl
  have nv : ¬ Both M H W (7 - b) v := fun f ↦ rb r (br k)
    (bothTrans (br k) ind disj bj f t jv vi)
  have av := diagonal M (br k) aj jv vi ia
  have va : M.L v a = M.L a u := by
    have := no v gv
    have := rev av rfl
    unfold Red at av ar
    omega
  have nu : ¬ Both M L W b u := by
    intro both
    obtain ⟨C,c,put⟩ := activeCover k cov cut ind apart disj wy hz lx
      (I := fun o ↦ o = u) (by rintro _ _ rfl rfl; simp [Red,M.L_self])
      (by rintro _ rfl; exact both)
    exact BlockPath c.block ar va rfl
      (by_contra fun o ↦ nv (pair.upper C c v gv.1 o))
      (by_contra fun o ↦ na (pair.upper C c a ha o)) (put u rfl)
  have single : Single M L W (7-b) (3 - M.L j i) u :=
    ⟨m.1,rep,by rwa [bd k],by rwa [bd k]⟩
  have inc := pair.cover j hj out
  by_cases f : M.L u a = 3 - M.L j i
  · exact na (pair.target k cov cut ind apart disj wy hz lx (rr r) single hj bj inc uj ha f)
  have eq : M.L a u = 3 - M.L j i := by have := rev ua rfl; unfold Red at ua r; omega
  exact pair.noPath k cov cut ind apart disj wy hz lx (rr r) single hj bj inc uj
    gv.1 nv ha (va.trans eq) eq

theorem Paired.contains (hj : H j) (t : Both M H W (7 - b) j) : B j := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (s v) (l : L s) (g : H v) (e : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) e).trans (bd k))
  by_contra n
  obtain ⟨w,ww,jw⟩ := pair.c.exit j n
  have aj : A j := by_contra fun o ↦ n (pair.cover j hj o)
  obtain ⟨d,r,miss⟩ := pair.a.block j aj
  obtain ⟨i,h,ji⟩ := bothAtExit M (br k) swap rc ind hj ww jw r
  exact pair.noEdge k cov cut ind apart disj wy hz lx h (fun f ↦ miss i f ji) t
    (reverseRed M (ji.symm ▸ r))

end RACatalog.S0N2.RA79.IndependentCut
