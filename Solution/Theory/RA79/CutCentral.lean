/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutCover

/-!
# Central edges after removing two blocks

Use four colours on the blocks. Each colour can be offered to one
independent part of the complement. If six colours are needed, some
red edge has both ends unable to accept any of their offers.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion

variable {X : Type*} {M : code.Rep X} {b : ℕ} {L H W : X → Prop} {x y z : X}

/-- Every colour offered at x is already used at a neighbour in the sample. -/
def Blocked (M : code.Rep X) (F : Finset X) (P : X → Prop) (f : X → Fin 4)
    (c : X → Fin 3) (offer : Fin 4 → Fin 3) (x : X) :=
  ¬ P x ∧ ∀ i, offer i = c x → ∃ y ∈ F, P y ∧ Red (M.L x y) ∧ f y = i

theorem blockedEdge (six : ExactPalette M 6) :
    ∃ F : Finset X, ∀ (P : X → Prop) (f : X → Fin 4) (c : X → Fin 3),
      (∀ x y, P x → P y → Red (M.L x y) → f x ≠ f y) →
      (∀ x y, ¬ P x → ¬ P y → Red (M.L x y) → c x ≠ c y) →
      ∀ offer, ∃ x ∈ F, ∃ y ∈ F, Red (M.L x y) ∧ c x ≠ c y ∧
        Blocked M F P f c offer x ∧ Blocked M F P f c offer y := by
  classical
  obtain ⟨F,test⟩ := six.2
  refine ⟨F,fun P f c proper parts offer ↦ ?_⟩
  have pick (x) : ∃ i : Fin 4, ¬ Blocked M F P f c offer x →
      (P x ∧ f x = i) ∨ (¬ P x ∧ offer i = c x ∧
        ∀ y ∈ F, P y → Red (M.L x y) → f y ≠ i) := by
    by_cases p : P x
    · exact ⟨f x,fun _ ↦ .inl ⟨p,rfl⟩⟩
    by_cases h : Blocked M F P f c offer x
    · exact ⟨0,fun n ↦ (n h).elim⟩
    simp only [Blocked,p,not_false_eq_true,true_and] at h
    push Not at h
    obtain ⟨i,e,m⟩ := h
    exact ⟨i,fun _ ↦ .inr ⟨p,e,m⟩⟩
  choose i good using pick
  let k (x) : Fin 5 := if Blocked M F P f c offer x then 4 else (i x).castSucc
  obtain ⟨x,hx,y,hy,r,e⟩ := test k
  have eq := congrArg Fin.val e
  unfold k at eq
  split_ifs at eq with u v v <;> simp only [Fin.val_castSucc] at eq
  · exact ⟨x,hx,y,hy,r,parts x y u.1 v.1 r,u,v⟩
  · omega
  · omega
  have same := Fin.ext eq
  rcases good x u with ⟨a,h⟩|⟨a,h,t⟩ <;> rcases good y v with ⟨d,j⟩|⟨d,j,s⟩
  · exact (proper x y a d r (h.trans (same.trans j.symm))).elim
  · exact (s x hx a (reverseRed M r) (h.trans same)).elim
  · exact (t y hy d r (j.trans same.symm)).elim
  exact (parts x y a d r (h.symm.trans ((congrArg offer same).trans j))).elim

open scoped Classical in
/-- The complement of the two blocks contains W and lies simultaneously
between separator points on every finite sample. The same finite set
forces a blocked edge for all offers and all proper block colourings. -/
theorem central (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
    (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
    (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
    (lx : L x) (wy : W y) (hz : H z) (six : ExactPalette M 6) :
    ∃ (A B : X → Prop) (F : Finset X) (c : X → Fin 3),
      Block M A ∧ Block M B ∧ ColoursOn M (fun i ↦ A i ∨ B i) 4 ∧
      (∀ i, W i → ¬ (A i ∨ B i)) ∧
      (∀ i, c i = if L i then 0 else if H i then 1 else 2) ∧
      (∀ i j, ¬ (A i ∨ B i) → ¬ (A j ∨ B j) → Red (M.L i j) → c i ≠ c j) ∧
      (∀ G : Finset X, ∃ l h, W l ∧ W h ∧ Extreme M G (7-b) l ∧ Extreme M G b h ∧
        ∀ i ∈ G, ¬ (A i ∨ B i) → M.L l i = b ∧ M.L i h = b) ∧
      ∀ f : X → Fin 4, (∀ i j, (A i ∨ B i) → (A j ∨ B j) → Red (M.L i j) → f i ≠ f j) →
        ∀ offer, ∃ i ∈ F, ∃ j ∈ F, Red (M.L i j) ∧ c i ≠ c j ∧
          Blocked M F (fun t ↦ A t ∨ B t) f c offer i ∧
          Blocked M F (fun t ↦ A t ∨ B t) f c offer j := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have revCut (s t) (a : L s) (g : H t) (e : M.L s t = 7 - b) :=
    cut t s g a ((flip M (br k) e).trans (bd k))
  obtain ⟨A,a,h,high⟩ := independentCover k cov cut ind apart disj lx wy hz
  obtain ⟨B,d,l,low⟩ := independentCover (br k) swap revCut ind disj apart hz wy lx
  obtain ⟨F,test⟩ := blockedEdge six
  let c (i) : Fin 3 := if L i then 0 else if H i then 1 else 2
  have parts : ∀ i j, ¬ (A i ∨ B i) → ¬ (A j ∨ B j) → Red (M.L i j) → c i ≠ c j := by
    intro i j p q r eq
    unfold c at eq
    split_ifs at eq with u v w w v w w <;> try contradiction
    · exact l i j ⟨u,fun e ↦ p (.inr e)⟩ ⟨v,fun e ↦ q (.inr e)⟩ r
    · apply h i j _ _ r <;> tauto
    apply ind i j _ _ r
    · have := cov i; tauto
    have := cov j; tauto
  refine ⟨A,B,F,c,a,d,?_,?_,fun _ ↦ rfl,parts,?_,fun f good ↦ test _ f c good parts⟩
  · obtain ⟨u,m⟩ := splitBlock M a
    obtain ⟨v,n⟩ := splitBlock M d
    let f (i) : Fin 4 := if A i then ⟨(u i).val,by omega⟩ else ⟨2+(v i).val,by omega⟩
    refine ⟨f,fun i j p q r eq ↦ ?_⟩
    have e := congrArg Fin.val eq
    unfold f at e
    split_ifs at e with s t t <;> simp only at e
    · exact m i j s t r (Fin.ext e)
    · omega
    · omega
    exact n i j (p.resolve_left s) (q.resolve_left t) r (by omega)
  · intro i w
    obtain ⟨u,_,_,wu,_,_,_,_,s⟩ := high {i}
    obtain ⟨v,_,_,wv,_,_,_,_,t⟩ := low {i}
    exact fun e ↦ e.elim (fun m ↦ ind i u w wu ((s i (by simp)).1 m))
      (fun m ↦ ind i v w wv ((t i (by simp)).1 m))
  · intro G
    obtain ⟨u,_,_,wu,hi,_,_,_,s⟩ := high G
    obtain ⟨v,_,_,wv,lo,_,_,_,t⟩ := low G
    exact ⟨v,u,wv,wu,lo,hi,fun i m n ↦
      ⟨(flip M (br k) ((t i m).2 (fun e ↦ n (.inr e))).1).trans (bd k),
        ((s i m).2 (fun e ↦ n (.inl e))).1⟩⟩

end RACatalog.S0N2.RA79.IndependentCut
