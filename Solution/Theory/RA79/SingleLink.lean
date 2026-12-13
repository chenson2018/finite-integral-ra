/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleBlank

/-! # An edge joining the singleton classes -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

include k cov cut ind apart disj wy hz lx

theorem signedLink {e : ℕ} (six : ExactPalette M 6) (r : Red d) (s : Red e)
    (a : SignedCover M L H W b d A) (c : SignedCover M H L W (7 - b) e B) :
    ∃ i p, H i ∧ ¬ A i ∧ L p ∧ ¬ B p ∧ M.L i p = d ∧ M.L p i = e := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (g : H v) (f : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) f).trans (bd k))
  have pick : ∃ i p, H i ∧ ¬ A i ∧ L p ∧ ¬ B p ∧ Red (M.L i p) := by
    by_contra! bad
    have fail : ¬ Colourable M 5 := by
      rintro ⟨f,diff⟩
      obtain ⟨_,test⟩ := six.2
      obtain ⟨u,_,v,_,g,m⟩ := test f
      exact diff u v g m
    rcases fixedOrBlank k cov cut ind apart disj wy hz lx six r a with g|⟨F,f,kf⟩
    · rcases fixedOrBlank (br k) swap rc ind disj apart wy lx hz six s c with h|⟨F,f,kf⟩
      · obtain ⟨small,low,_⟩ := smallSides k cov cut ind apart disj wy hz lx six
        exact fail (fiveOfFixed k cov cut ind apart disj wy hz lx small low g h
          fun i p m n ↦ bad i p m.1 m.2 n.1 n.2)
      obtain ⟨i,m,n⟩ := a.nonempty k cov cut ind disj wy hz
      exact fail (fiveOfBlankBeside (br k) swap rc ind disj apart wy lx hz s c f
        (fun _ u ↦ (kf _ u).mp) (p := i) (by rw [bd k]; exact ⟨m,a.core i m n⟩)
        (fun p l o ↦ bad i p m n l o))
    obtain ⟨p,m,n⟩ := c.nonempty (br k) swap rc ind apart wy lx
    exact fail (fiveOfBlankBeside k cov cut ind apart disj wy hz lx r a f
      (fun _ u ↦ (kf _ u).mp) ⟨m,c.core p m n⟩
      (fun i h o ip ↦ bad i p h o m n (reverseRed M ip)))
  obtain ⟨i,p,h,n,l,m,ip⟩ := pick
  have pi := reverseRed M ip
  have left := (upperIff (br k) swap rc ind disj apart wy lx h l ip).mp (c.core p l m)
  have right := (upperIff k cov cut ind apart disj wy hz l h pi).mp (a.core i h n)
  exact ⟨i,p,h,n,l,m,(a.sign i h n).eq r ip left,(c.sign p l m).eq s pi (by rwa [bd k])⟩

/-- The singleton complements are unique on their respective sides.
They have opposite returning signs and are joined by a red edge. -/
def LinkedClasses (M : code.Rep X) (L H W : X → Prop) (b : ℕ) :=
  SmallSides M L H W b ∧ ∃ A B d, Red d ∧ SignedCover M L H W b d A ∧
    SignedCover M H L W (7 - b) (3 - d) B ∧
    ∃ i p, H i ∧ ¬ A i ∧ L p ∧ ¬ B p ∧ M.L i p = d

theorem sixLinked (six : ExactPalette M 6) : LinkedClasses M L H W b := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s v) (l : L s) (g : H v) (f : M.L s v = 7 - b) :=
    cut v s g l ((flip M (br k) f).trans (bd k))
  obtain ⟨A,a,_,n,d,r,u⟩ := sixNeedsSingle k cov cut ind apart disj wy hz lx six
  obtain ⟨B,c,_,m,e,s,v⟩ := sixNeedsSingle (br k) swap rc ind disj apart wy lx hz six
  have f := a.signed r u n
  have g := c.signed s v m
  obtain ⟨i,p,h,o,l,t,ip,pi⟩ := signedLink k cov cut ind apart disj wy hz lx six r s f g
  have eq := pi.symm.trans (rev r ip)
  exact ⟨smallSides k cov cut ind apart disj wy hz lx six,A,B,d,r,f,eq ▸ g,i,p,h,o,l,t,ip⟩

end RACatalog.S0N2.RA79.IndependentCut
