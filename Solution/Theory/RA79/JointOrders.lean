/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointRoots

/-! # A half-graph and a chain of simultaneous roots of any given order -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion Cslib.RelationAlgebra
universe u v
variable {X : Type u} {M : code.Rep X}

def FiniteJointRoots (M : code.Rep X) :=
  ∃ a b c d, ∀ n : ℕ, ∃ p x y : Fin n → X, JointRoots M p x y a b c d

theorem forcedJointRoots [Nonempty X] (M : code.Rep X) : FiniteJointRoots M := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have get : ∀ᶠ n in U, ∃ t : Fin 5 × Fin 5 × Fin 5 × Fin 5,
      ∃ p x y : Fin n → X, JointRoots M p x y t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    apply Eventually.of_forall
    intro n
    obtain ⟨p,x,y,a,b,c,d,o⟩ := finiteJoint M n
    have r := o.red
    have h := o.blue
    have k := o.first
    have l := o.second
    unfold Red at r
    exact ⟨(⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,⟨d,by omega⟩),p,x,y,o⟩
  obtain ⟨⟨a,b,c,d⟩,t⟩ := Ultrafilter.eventually_exists_iff.mp get
  refine ⟨a,b,c,d,fun n ↦ ?_⟩
  obtain ⟨m,⟨p,x,y,o⟩,le⟩ := (t.and
    ((eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _))).exists
  let f := Fin.castLE le
  have inc : StrictMono f := fun _ _ h ↦ h
  exact ⟨p ∘ f,x ∘ f,y ∘ f,⟨o.red,o.blue,o.first,o.second,
    fun _ _ h ↦ o.chains _ _ (inc h),fun _ _ h ↦ o.early _ _ (inc.monotone h),
    fun _ _ h ↦ o.late _ _ (inc h)⟩,fun _ _ h ↦ o.order _ _ (inc h),
    fun _ _ ↦ o.anchors _ _⟩

theorem catalogJointRoots {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    FiniteJointRoots (sound.repOfNetwork sat) := by
  let : Nonempty X := ⟨root⟩
  exact forcedJointRoots _

/-- Simultaneously prescribe the order of all three chains. Every finite part
of the enlarged representation has a copy on the original base. -/
theorem extendJointRoots [Nonempty X] (M : code.Rep X) (I : Type v) [LinearOrder I] :
    ∃ (Y : Type (max u v)) (R : code.Rep Y) (e : X → Y), Function.Injective e ∧
      (∀ x y, R.L (e x) (e y) = M.L x y) ∧ FiniteCopies M R ∧
      ∃ (p x y : I → Y) (a b c d : ℕ), JointRoots R p x y a b c d := by
  classical
  obtain ⟨a,b,c,d,t⟩ := forcedJointRoots M
  choose p x y o using t
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  let R := Extension.rep M U
  let e : X → Germ (U : Filter (Finset I)) X := Germ.const
  let pos (F : Finset I) (i : I) : Fin (F.card + 1) :=
    ⟨(F.filter (· < i)).card,Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  have lt {i j : I} (h : i < j) : ∀ᶠ F in U, pos F i < pos F j := by
    apply ((eventually_ge_atTop ({i} : Finset I)).filter_mono (Ultrafilter.of_le _)).mono
    intro F f
    apply Finset.card_lt_card (s := F.filter (· < i)) (t := F.filter (· < j))
    constructor
    · intro z hz
      obtain ⟨m,n⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨m,n.trans h⟩
    intro g
    exact (lt_irrefl i) (Finset.mem_filter.mp
      (g (Finset.mem_filter.mpr ⟨f (Finset.mem_singleton_self _),h⟩))).2
  let lift (s : ∀ n, Fin n → X) (i : I) : Germ (U : Filter (Finset I)) X :=
    Germ.ofFun fun F ↦ s _ (pos F i)
  have old : ∀ x y, R.L (e x) (e y) = M.L x y := Extension.preserves M U
  have inj : Function.Injective e := fun s t eq ↦ (M.eq_zero_iff s t).mp
    ((old s t).symm.trans ((R.eq_zero_iff _ _).mpr eq))
  refine ⟨_,R,e,inj,old,Extension.copies M U,lift p,lift x,lift y,a,b,c,d,
    ⟨(o 0).red,(o 0).blue,(o 0).first,(o 0).second,?_,?_,?_⟩,?_,?_⟩
  · exact fun _ _ h ↦ ⟨Extension.label_eq M U ((lt h).mono fun _ l ↦ ((o _).chains _ _ l).1),
      Extension.label_eq M U ((lt h).mono fun _ l ↦ ((o _).chains _ _ l).2)⟩
  · intro i j h
    have le : ∀ᶠ F in U, pos F i ≤ pos F j := by
      rcases h.eq_or_lt with rfl|l
      · exact Eventually.of_forall fun _ ↦ le_rfl
      exact (lt l).mono fun _ v ↦ v.le
    exact Extension.label_eq M U (le.mono fun _ l ↦ (o _).early _ _ l)
  · exact fun _ _ h ↦ Extension.label_eq M U ((lt h).mono fun _ l ↦ (o _).late _ _ l)
  · exact fun _ _ h ↦ Extension.label_eq M U ((lt h).mono fun _ l ↦ (o _).order _ _ l)
  exact fun i j ↦ ⟨Extension.label_eq M U (Eventually.of_forall fun F ↦
      ((o _).anchors (pos F i) (pos F j)).1),
    Extension.label_eq M U (Eventually.of_forall fun F ↦
      ((o _).anchors (pos F i) (pos F j)).2)⟩

theorem representable_iff_jointRoots (I : Type) [LinearOrder I] :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y) (p x y : I → Y) (a b c d : ℕ),
        JointRoots R p x y a b c d := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨X,h,⟨M⟩⟩
    obtain ⟨Y,R,e,_,_,_,p,x,y,a,b,c,d,t⟩ := extendJointRoots M I
    exact ⟨Y,⟨e (Classical.choice h)⟩,R,p,x,y,a,b,c,d,t⟩
  rintro ⟨Y,h,R,_⟩
  exact ⟨Y,h,⟨R⟩⟩

end RACatalog.S0N2.RA79
