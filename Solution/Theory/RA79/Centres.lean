/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.InfiniteDegree

/-!
# Two centres of infinite red degree in a limiting wall of 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} (M : code.Rep X)

namespace BlueDual

def swap (d : ℕ) := if d = 3 then 4 else if d = 4 then 3 else d

theorem invol (d : ℕ) : swap (swap d) = d := by unfold swap; split_ifs <;> omega

theorem red (d : ℕ) : Red (swap d) ↔ Red d := by unfold swap Red; split_ifs <;> omega

theorem fixed {d} (r : Red d) : swap d = d := by unfold swap; unfold Red at r; split_ifs <;> omega

theorem mapped (a b c : ℕ) (ha : a < code.k) (hb : b < code.k)
    (hc : c < code.k) (ok : code.cyc a b c = true) :
    code.cyc (swap a) (swap b) (swap c) = true := by
  have all : ∀ i j k : Fin 5, code.cyc i j k = true →
      code.cyc (swap i) (swap j) (swap k) = true := by decide +kernel
  exact all ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ok

theorem bound {i : ℕ} (lt : i < code.k) : swap i < code.k := by
  change i < 5 at lt
  change swap i < 5
  unfold swap
  split_ifs <;> omega

def dual : code.Rep X where
  L x y := swap (M.L x y)
  lt x y := bound (M.lt x y)
  eq_zero_iff x y := by
    rw [← M.eq_zero_iff]
    exact ⟨fun e ↦ (invol _).symm.trans (congrArg swap e),congrArg swap⟩
  cyc x y z := mapped _ _ _ (M.lt x z) (M.lt z y) (M.lt x y) (M.cyc x y z)
  wit x y a b ha hb ok := by
    have e := mapped a b _ ha hb (bound (M.lt x y)) ok
    rw [invol] at e
    obtain ⟨z,h,k⟩ := M.wit x y _ _ (bound ha) (bound hb) e
    exact ⟨z,by rw [h,invol],by rw [k,invol]⟩

theorem rich {A : X → Prop} : Rich (dual M) A ↔ Rich M A := by
  simp only [Rich,dual,red]

theorem nested : Nested (dual M) ↔ Nested M := by
  simp only [Nested,Rich,RichIn,dual,red]

theorem block {A : X → Prop} (b : Block M A) : Block (dual M) A := by
  intro x ax
  obtain ⟨d,rd,miss⟩ := b _ ax
  exact ⟨d,rd,fun y ay e ↦ miss y ay
    ((invol _).symm.trans ((congrArg swap e).trans (fixed rd)))⟩

variable {M}

def reflect (P : Frame M) : Frame (dual M) where
  b := swap P.b
  blue := by rcases P.blue with e | e <;> rw [e] <;> decide
  f x := swap (P.f x)
  L := P.L
  H := P.H
  W := P.W
  fl _ a := congrArg swap (P.fl _ a)
  fh x a := by
    rw [P.fh x a]
    rcases P.blue with e | e <;> rw [e] <;> rfl
  fw _ a := (red _).mpr (P.fw _ a)
  cover := P.cover
  cut x y h l e := P.cut x y h l ((invol _).symm.trans ((congrArg swap e).trans (invol _)))
  low := block M P.low
  high := block M P.high
  wall := block M P.wall
  richL := (rich M).mpr P.richL
  richH := (rich M).mpr P.richH
  richW := (rich M).mpr P.richW
  frequent F := by
    obtain ⟨t,l,ok⟩ := P.frequent F
    exact ⟨t,l,fun x e ↦ congrArg swap (ok x e)⟩

theorem sparse (P : Frame M) (x : X) :
    SparseAt (dual M) (reflect P).W x ↔ SparseAt M P.W x := by
  change Set.Finite {y | P.W y ∧ Red (swap (M.L x y))} ↔ _
  simp only [red,SparseAt]

theorem nestedLow (P : Frame M) :
    NestedIn (dual M) (reflect P).forward.L ↔ NestedIn M P.forward.H := by
  have eq : (reflect P).forward.L = P.forward.H := by
    funext x
    change (swap (P.f x) = 3) = (P.f x = 4)
    apply propext
    unfold swap
    split_ifs <;> omega
  rw [eq]
  simp only [NestedIn,RichIn,dual,red]

theorem nestedHigh (P : Frame M) :
    NestedIn (dual M) (reflect P).forward.H ↔ NestedIn M P.forward.L := by
  have eq : (reflect P).forward.H = P.forward.L := by
    funext x
    change (swap (P.f x) = 4) = (P.f x = 3)
    apply propext
    unfold swap
    split_ifs <;> omega
  rw [eq]
  simp only [NestedIn,RichIn,dual,red]

end BlueDual

namespace Frame

variable {M} (P : Frame M)

theorem centreBelow (upper : ¬ NestedIn M P.forward.H) {p y : X}
    (sp : SparseAt M P.W p) (sy : SparseAt M P.W y)
    (py : Red (M.L p y)) (E : Finset X) (few : ∀ x, P.W x → x ∉ E → SparseAt M P.W x) :
    ∃ z, P.W z ∧ M.L y z = 4 ∧ Set.Infinite {t | P.W t ∧ Red (M.L z t)} := by
  let Q := BlueDual.reflect P
  have thin := mt (BlueDual.nestedLow P).mp upper
  obtain ⟨z,wz,yz,inf⟩ := Q.centreAbove thin ((BlueDual.sparse P p).mpr sp)
    ((BlueDual.sparse P y).mpr sy) ((BlueDual.red _).mpr py) E
    (fun x a e ↦ (BlueDual.sparse P x).mpr (few _ a e))
  exact ⟨z,wz,(BlueDual.invol _).symm.trans (congrArg BlueDual.swap yz),
    fun fin ↦ inf ((BlueDual.sparse P z).mpr fin)⟩

/-- Deleting any single vertex still leaves a centre of infinite
degree in the original wall. -/
theorem centreAwayOfThin (thin : ¬ NestedIn M P.forward.L)
    (upper : ¬ NestedIn M P.forward.H) (e : X) :
    ∃ x, P.W x ∧ x ≠ e ∧ Set.Infinite {y | P.W y ∧ Red (M.L x y)} := by
  classical
  by_contra! sparse
  obtain ⟨p,y,wp,wy,np,ny,py⟩ :=
    separatorAway M P.forward.cover P.forward.low P.forward.high P.forward.cut e
  have few (x) (a : P.W x) (n : x ∉ ({e} : Finset X)) : SparseAt M P.W x :=
    sparse x a (by simpa using n)
  obtain ⟨u,wu,yu,iu⟩ := P.centreAbove thin (sparse p wp np) (sparse y wy ny) py {e} few
  obtain ⟨v,wv,yv,iv⟩ := P.centreBelow upper (sparse p wp np) (sparse y wy ny) py {e} few
  have a : u = e := Classical.byContradiction fun ne ↦ iu (sparse u wu ne)
  have b : v = e := Classical.byContradiction fun ne ↦ iv (sparse v wv ne)
  rw [a] at yu
  rw [b] at yv
  omega

theorem centreAway (none : ¬ Nested M) (e : X) :
    ∃ x, P.W x ∧ x ≠ e ∧ Set.Infinite {y | P.W y ∧ Red (M.L x y)} :=
  P.centreAwayOfThin (fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inl rfl),t⟩)
    (fun ⟨T,t⟩ ↦ none ⟨_,T,P.colourRich (.inr rfl),t⟩) e

end Frame

open Cslib.RelationAlgebra

/-- Two distinct points have infinite red degree in the same rich set.
Thus finite selections of spokes from both stars have infinitely many
common cyclic completers, even when the two selections are made jointly. -/
def TwoCentres :=
  ∃ (A : X → Prop) (x y : X), Rich M A ∧ A x ∧ A y ∧ x ≠ y ∧
    Set.Infinite {t | A t ∧ Red (M.L x t)} ∧ Set.Infinite {t | A t ∧ Red (M.L y t)}

theorem twoCentres [Nonempty X] : TwoCentres M := by
  classical
  by_cases n : Nested M
  · obtain ⟨A,T,r,sub,i,w⟩ := n
    have many (x) (tx : T x) : Set.Infinite {t | A t ∧ Red (M.L x t)} := by
      intro fin
      obtain ⟨z,out,az,t⟩ := w (insert x fin.toFinset)
      exact out (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨az,t x (by simp) tx⟩))
    obtain ⟨x,tx⟩ := i.nonempty
    obtain ⟨y,ty,out⟩ := i.exists_notMem_finset {x}
    exact ⟨A,x,y,r,sub x tx,sub y ty,fun e ↦ out (by simp [e]),many x tx,many y ty⟩
  obtain ⟨root⟩ := ‹Nonempty X›
  obtain ⟨P,_⟩ := avoidSign M root (.inl rfl)
  obtain ⟨x,wx,ix⟩ := P.infiniteDegree n
  obtain ⟨y,wy,ne,iy⟩ := P.centreAway n x
  exact ⟨P.W,x,y,P.richW,wx,wy,ne.symm,ix,iy⟩

theorem catalogTwoCentres {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    TwoCentres (sound.repOfNetwork sat) := by
  have : Nonempty X := ⟨root⟩
  exact twoCentres _

end RACatalog.S0N2.RA79
