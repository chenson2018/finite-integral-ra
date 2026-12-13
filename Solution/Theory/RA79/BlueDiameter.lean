/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutFive
public import Solution.Theory.RA79.BlockDiameter

/-! # Purely blue paths after deleting an independent set -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion IndependentCut Cslib.RelationAlgebra

/-- All steps are forward blue. -/
inductive BlueWalk {X : Type*} (M : code.Rep X) (W : X → Prop) (x : X) :
    ℕ → X → Prop
  | nil : BlueWalk M W x 0 x
  | snoc {n y z} : BlueWalk M W x n y → ¬ W y → ¬ W z →
      M.L y z = 3 → BlueWalk M W x (n+1) z

variable {X : Type*} {M : code.Rep X} {W : X → Prop} {x y : X}

/-- With six colours, the blue digraph remains strongly connected
after deleting any independent set of the red graph. -/
theorem blueConnected (n : ¬ Colourable M 5) (ind : Independent M W)
    (u : ¬ W x) (v : ¬ W y) : ∃ l, BlueWalk M W x l y := by
  classical
  obtain ⟨D,a,sub,ux,vy,w,wd⟩ :
      ∃ D, Independent M D ∧ (∀ z, W z → D z) ∧ ¬ D x ∧ ¬ D y ∧ ∃ w, D w := by
    by_cases ex : ∃ z, W z
    · exact ⟨W,ind,fun _ h ↦ h,u,v,ex⟩
    have : Infinite X := catalogInfinite (sound.saturated_networkOfRep M) x
    obtain ⟨w,o⟩ := Infinite.exists_notMem_finset ({x,y} : Finset X)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at o
    exact ⟨fun z ↦ z = w,by rintro _ _ rfl rfl; simp [Red,M.L_self],
      fun z h ↦ (ex ⟨z,h⟩).elim,Ne.symm o.1,Ne.symm o.2,w,rfl⟩
  let H (t) := ¬ D t ∧ ∃ l, BlueWalk M W x l t
  let L (t) := ¬ D t ∧ ¬ H t
  have cov (t) : L t ∨ H t ∨ D t := by unfold L; tauto
  have cut (i j) (hi : H i) (lj : L j) (ij : M.L i j = 3) : False := by
    obtain ⟨l,p⟩ := hi.2
    exact lj.2 ⟨lj.1,l+1,p.snoc (mt (sub _) hi.1) (mt (sub _) lj.1) ij⟩
  by_contra fail
  exact n (fiveOfSeparator (.inl rfl) cov cut a (fun _ h ↦ h.1) (fun _ h ↦ h.1) wd
    (show H x from ⟨ux,0,.nil⟩) (show L y from ⟨vy,fun h ↦ fail h.2⟩))

namespace Deletion.Product
variable {Y : ℕ → Type*} (R : ∀ n, code.Rep (Y n)) (A : ∀ n, Y n → Prop)

theorem independent (h : ∀ n, Independent (R n) (A n)) :
    Independent (network R) (part A) := by
  intro s t l m e
  obtain ⟨i,g,k,f⟩ := ((show ∀ᶠ n in F, A n (s.out n) from l).and
    ((show ∀ᶠ n in F, A n (t.out n) from m).and (hit R s t))).exists
  exact h i _ _ g k (by rw [f]; exact e)

theorem blueTransfer {s t : Point Y} {l : ℕ} (p : BlueWalk (network R) (part A) s l t) :
    ∀ᶠ n in F, BlueWalk (R n) (A n) (s.out n) l (t.out n) := by
  induction p with
  | nil => exact Eventually.of_forall fun _ ↦ .nil
  | @snoc _ y z _ u v e ih =>
    filter_upwards [ih,outside A u,outside A v,hit R y z] with i w g h f
    exact w.snoc g h (f.trans e)

end Deletion.Product

/-- For a fixed representation needing six colours, the bound
is independent of the deletion and the two endpoints. -/
theorem blueDiameter (n : ¬ Colourable M 5) :
    ∃ N : ℕ, ∀ W, Independent M W → ∀ x y, ¬ W x → ¬ W y →
      ∃ l ≤ N, BlueWalk M W x l y := by
  classical
  open Deletion.Product in
    by_contra! fail
    choose A a x y u v bad using fail
    let R : ℕ → code.Rep X := fun _ ↦ M
    have large : ¬ Colourable (network R) 5 := by
      rintro ⟨k,p⟩
      refine n ⟨fun z ↦ k (put (fun _ ↦ z)),fun s t r ↦ p _ _ ?_⟩
      obtain ⟨_,i,j,e⟩ := ((out (fun _ : ℕ ↦ s)).and ((out (fun _ : ℕ ↦ t)).and
        (hit R (put (fun _ ↦ s)) (put (fun _ ↦ t))))).exists
      rw [i,j] at e
      change Red (label R (put (fun _ ↦ s)) (put (fun _ ↦ t)))
      rw [← e]
      exact r
    obtain ⟨l,p⟩ := blueConnected large (independent R A a) (avoid A u) (avoid A v)
    have big : ∀ᶠ i in F, l ≤ i := (eventually_ge_atTop l).filter_mono (Ultrafilter.of_le _)
    obtain ⟨i,e,f,w,g⟩ := ((out x).and ((out y).and (big.and (blueTransfer R A p)))).exists
    exact bad i l w (by rwa [e,f] at g)

end RACatalog.S0N2.RA79
