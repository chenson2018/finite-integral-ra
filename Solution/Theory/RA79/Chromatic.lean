/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Four
public import Solution.Theory.RA79.Aligned
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Chromatic bounds for 79₈₃

Every representation has red chromatic number four, five or six.
One finite sample witnesses the lower bound for its exact number.
In the six-colour case this sample has a red edge outside any two blocks.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

def Colourable (n : ℕ) := ∃ k : X → Fin n, ∀ x y, Red (M.L x y) → k x ≠ k y

theorem splitBlock {A : X → Prop} (a : Block M A) :
    ∃ f : X → Fin 2, ∀ x y, A x → A y → Red (M.L x y) → f x ≠ f y := by
  classical
  let f (x) : Fin 2 := if ∃ y, A y ∧ M.L x y = 1 then 1 else 0
  have diff {x y} (ax : A x) (ay : A y) (xy : M.L x y = 1) : f x ≠ f y := by
    have e : ∃ t, A t ∧ M.L x t = 1 := ⟨y,ay,xy⟩
    have n : ¬ ∃ t, A t ∧ M.L y t = 1 := by
      rintro ⟨t,at',yt⟩
      obtain ⟨d,rd,h⟩ := a y ay
      rcases rd with rfl | rfl
      · exact h t at' yt
      · exact h x ax (by rw [M.L_conv sound.lawful x y,xy]; rfl)
    simp [f,e,n]
  refine ⟨f,fun x y ax ay r ↦ ?_⟩
  rcases r with e | e
  · exact diff ax ay e
  · exact (diff ay ax (by rw [M.L_conv sound.lawful x y,e]; rfl)).symm

-- Use four colours for the first two blocks, with the remaining colours
-- reserved for points outside both.
theorem palette {A B : X → Prop} (a : Block M A) (b : Block M B) {n : ℕ}
    (f : X → Fin n) :
    ∃ k : X → Fin (4+n), ∀ x y, Red (M.L x y) → k x = k y →
      ¬ A x ∧ ¬ B x ∧ ¬ A y ∧ ¬ B y ∧ f x = f y := by
  classical
  obtain ⟨u,hu⟩ := splitBlock M a
  obtain ⟨v,hv⟩ := splitBlock M b
  let k (x) : Fin (4+n) :=
    if A x then ⟨(u x).val,by omega⟩ else
    if B x then ⟨2+(v x).val,by omega⟩ else ⟨4+(f x).val,by omega⟩
  refine ⟨k,fun x y r e ↦ ?_⟩
  have eq := congrArg Fin.val e
  have a' (ax : A x) (ay : A y) := hu _ _ ax ay r
  have b' (bx : B x) (by' : B y) := hv _ _ bx by' r
  unfold k at eq
  split_ifs at eq <;> simp only at eq <;> first
    | exact (a' (by assumption) (by assumption) (by omega)).elim
    | exact (b' (by assumption) (by assumption) (by omega)).elim
    | omega
    | exact ⟨by assumption,by assumption,by assumption,by assumption,by omega⟩

theorem sixOfCover {A B C : X → Prop} (cov : ∀ x, A x ∨ B x ∨ C x)
    (a : Block M A) (b : Block M B) (c : Block M C) : Colourable M 6 := by
  obtain ⟨f,h⟩ := splitBlock M c
  obtain ⟨k,rule⟩ := palette M a b f
  refine ⟨k,fun x y r e ↦ ?_⟩
  obtain ⟨ax,bx,ay,by',eq⟩ := rule x y r e
  exact h x y (((cov x).resolve_left ax).resolve_left bx)
    (((cov y).resolve_left ay).resolve_left by') r eq

theorem six [Nonempty X] : Colourable M 6 := by
  obtain ⟨root⟩ := ‹Nonempty X›
  choose l h w ret _ using returns M root (.inl rfl) (.inl rfl)
  obtain ⟨P,_⟩ := frameOfReturns M l h w ret
  exact sixOfCover M P.cover P.low P.high P.wall

/-- A finite sample requires n colours, and n suffice on the whole base. -/
def ExactPalette (n : ℕ) :=
  Colourable M n ∧ ∃ F : Finset X, ∀ k : X → Fin (n-1),
    ∃ x ∈ F, ∃ y ∈ F, Red (M.L x y) ∧ k x = k y

private theorem exactOfBounds (n : ℕ) (top : Colourable M n) (low : ¬ Colourable M (n-1)) :
    ExactPalette M n :=
  ⟨top,finitePalette M _ fun k h ↦ low ⟨k,h⟩⟩

theorem rangeOfColours [Nonempty X] :
    ExactPalette M 4 ∨ ExactPalette M 5 ∨ ExactPalette M 6 := by
  by_cases a : Colourable M 4
  · exact .inl (exactOfBounds M 4 a fun ⟨k,p⟩ ↦ noProperThree M k p)
  by_cases b : Colourable M 5
  · exact .inr (.inl (exactOfBounds M 5 b a))
  · exact .inr (.inr (exactOfBounds M 6 (six M) b))

theorem outsideTwo (exactSix : ExactPalette M 6) :
    ∃ F : Finset X, ∀ A B, Block M A → Block M B →
      ∃ x ∈ F, ∃ y ∈ F, Red (M.L x y) ∧ ¬ A x ∧ ¬ B x ∧ ¬ A y ∧ ¬ B y := by
  obtain ⟨F,test⟩ := exactSix.2
  refine ⟨F,fun A B a b ↦ ?_⟩
  obtain ⟨k,rule⟩ := palette M a b (fun _ ↦ (0 : Fin 1))
  obtain ⟨x,hx,y,hy,r,e⟩ := test k
  obtain ⟨ax,bx,ay,by',_⟩ := rule x y r e
  exact ⟨x,hx,y,hy,r,ax,bx,ay,by'⟩

theorem representable_iff_palette : Representable (ComplexAlgebra ra79) ↔
    ∃ (Y : Type) (_ : Infinite Y) (R : code.Rep Y),
      ExactPalette R 4 ∨ ExactPalette R 5 ∨ ExactPalette R 6 := by
  rw [sound.representable_iff]
  constructor
  · rintro ⟨Y,h,⟨R⟩⟩
    let y := Classical.choice h
    exact ⟨Y,catalogInfinite (sound.saturated_networkOfRep R) y,R,rangeOfColours R⟩
  · rintro ⟨Y,_,R,_⟩
    exact ⟨Y,inferInstance,⟨R⟩⟩

/-- The two endpoints see a in red and have no red contact with b or c. -/
def ExclusiveEdge (F : Finset X) (a b c : X) :=
  ∃ x ∈ F, ∃ y ∈ F, M.L x y = 1 ∧ M.L y a = 1 ∧ M.L a x = 1 ∧
    ¬ Red (M.L x b) ∧ ¬ Red (M.L x c) ∧ ¬ Red (M.L y b) ∧ ¬ Red (M.L y c)

theorem neighbourhood (z : X) : Block M (fun x ↦ Red (M.L x z)) :=
  limitBlock M (f := (Filter.atTop : Filter ℕ)) (fun _ ↦ z)
    fun _ h ↦ Filter.Eventually.of_forall fun _ ↦ h

private theorem orientedOutside (exactSix : ExactPalette M 6) :
    ∃ F : Finset X, ∀ b c, ∃ x ∈ F, ∃ y ∈ F, M.L x y = 1 ∧
      ¬ Red (M.L x b) ∧ ¬ Red (M.L x c) ∧ ¬ Red (M.L y b) ∧ ¬ Red (M.L y c) := by
  obtain ⟨F,test⟩ := outsideTwo M exactSix
  refine ⟨F,fun b c ↦ ?_⟩
  obtain ⟨x,fx,y,fy,r,xb,xc,yb,yc⟩ := test _ _ (neighbourhood M b) (neighbourhood M c)
  rcases r with e | e
  · exact ⟨x,fx,y,fy,e,xb,xc,yb,yc⟩
  · exact ⟨y,fy,x,fx,by rw [M.L_conv sound.lawful x y,e]; rfl,yb,yc,xb,xc⟩

/-- If six colours are needed, a single finite test forces three disjoint
red edges, each completed by just one of the three roles of each return. -/
theorem exclusiveTest (exactSix : ExactPalette M 6) :
    ∃ F : Finset X, ∀ l h w, Return M F l h w →
      ExclusiveEdge M F l h w ∧ ExclusiveEdge M F h l w ∧ ExclusiveEdge M F w l h := by
  obtain ⟨F,test⟩ := orientedOutside M exactSix
  have get (a b c : X)
      (cover : ∀ x ∈ F, ¬ Red (M.L x b) → ¬ Red (M.L x c) → Red (M.L x a)) :
      ExclusiveEdge M F a b c := by
    obtain ⟨x,fx,y,fy,xy,xb,xc,yb,yc⟩ := test b c
    obtain ⟨ya,ax⟩ := redTriangle M xy (cover _ fx xb xc) (cover _ fy yb yc)
    exact ⟨x,fx,y,fy,xy,ya,ax,xb,xc,yb,yc⟩
  refine ⟨F,fun l h w t ↦ ?_⟩
  have cover (x) (fx : x ∈ F) : Red (M.L x l) ∨ Red (M.L x h) ∨ Red (M.L x w) := by
    obtain ⟨a,b⟩ := t.sides fx
    have nz : M.L x w ≠ 0 := by
      intro e
      have z := t.high x fx
      rw [(M.eq_zero_iff _ _).mp e,flip M (.inl rfl) t.up] at z
      unfold Red at z
      omega
    have lt : M.L x w < 5 := M.lt x w
    unfold Red at *
    omega
  exact ⟨get l h w (fun x e h w ↦ (cover x e).resolve_right (not_or.mpr ⟨h,w⟩)),
    get h l w (fun x e l w ↦ ((cover x e).resolve_left l).resolve_right w),
    get w l h (fun x e l h ↦ ((cover x e).resolve_left l).resolve_left h)⟩

/-- Over one finite test, all the returns from h to l simultaneously
complete the same directed edge between l and h. In particular, the
set of return middles is a blue chain. -/
theorem returnChain (exactSix : ExactPalette M 6) :
    ∃ F : Finset X, ∀ l h, Extreme M F 4 l → Extreme M F 3 h →
      ∃ x ∈ F, ∃ y ∈ F, M.L x y = 1 ∧
        M.L l x = 3 ∧ M.L x h = 3 ∧ M.L l y = 3 ∧ M.L y h = 3 ∧
        (∀ w, M.L h w = 3 → M.L w l = 3 → M.L y w = 1 ∧ M.L w x = 1) ∧
        Independent M (fun w ↦ M.L h w = 3 ∧ M.L w l = 3) := by
  obtain ⟨F,test⟩ := orientedOutside M exactSix
  refine ⟨F,fun l h lo hi ↦ ?_⟩
  obtain ⟨x,fx,y,fy,xy,xl,xh,yl,yh⟩ := test l h
  have all : ∀ w, M.L h w = 3 → M.L w l = 3 → M.L y w = 1 ∧ M.L w x = 1 := by
    intro w hw wl
    have hit (z) (fz : z ∈ F) (zl : ¬ Red (M.L z l)) (zh : ¬ Red (M.L z h)) :
        Red (M.L z w) := by
      by_contra n
      have zw := step M (.inl rfl) ((hi z fz).resolve_left zh) hw n
      have := step M (.inl rfl) zw wl zl
      have := (lo z fz).resolve_left zl
      omega
    exact redTriangle M xy (hit x fx xl xh) (hit y fy yl yh)
  exact ⟨x,fx,y,fy,xy,flip M (.inr rfl) ((lo x fx).resolve_left xl),
    (hi x fx).resolve_left xh,flip M (.inr rfl) ((lo y fy).resolve_left yl),
    (hi y fy).resolve_left yh,all,fun p q a b ↦
      comparable M (.inl rfl) (all p a.1 a.2).1 (all q b.1 b.2).1⟩

end RACatalog.S0N2.RA79
