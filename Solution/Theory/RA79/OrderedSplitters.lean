/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.ChainExtension
public import Solution.Theory.RA79.LocalSplitters
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Splitters on arbitrary orders in 79₈₃

Choose a red path for every increasing pair on each of the three
orders. All the middle points for one order may be required to be
independent and to see third vertices with labels depending only on
the index order. The construction works without excluding half-graphs.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X I : Type*} {M : code.Rep X} [LinearOrder I]

/-- The three labels describe comparisons before, inside and after the
interval selected by a splitter. -/
structure OrderedSplitters (M : code.Rep X) (x : I → X) (t : I → I → X)
    (a b c : ℕ) : Prop where
  path : ∀ i j, i < j → M.L (x i) (t i j) = 1 ∧ M.L (t i j) (x j) = 1
  independent : ∀ i j k l, i < j → k < l → ¬ Red (M.L (t i j) (t k l))
  labels : ∀ i j k, i < j → j < k →
    M.L (x i) (t j k) = a ∧ M.L (x j) (t i k) = b ∧ M.L (x k) (t i j) = c

def SplitOrder (M : code.Rep X) (x : I → X) := ∃ t a b c, OrderedSplitters M x t a b c

def ThreeSplitOrders (M : code.Rep X) (I : Type*) [LinearOrder I] :=
  ∃ x y z : I → X, OrderedParts M x y z ∧ SplitOrder M x ∧ SplitOrder M y ∧ SplitOrder M z

/-- All three families can be chosen at the same time. -/
theorem ThreeOrders.splitNat (h : ThreeOrders M ℕ) : ThreeSplitOrders M ℕ := by
  obtain ⟨x,y,z,ord,cyc⟩ := h
  have pick (u : ℕ → X) (b : ∀ i j, i < j → M.L (u i) (u j) = 3) :
      ∃ f : ℕ → ℕ, StrictMono f ∧ SplitOrder M (u ∘ f) := by
    have blue : BlueChain M u := ⟨3,.inl rfl,b⟩
    obtain ⟨f,up,t,a,b,c,s,_⟩ := blue.pairSplitters
    exact ⟨f,up,t,a,b,c,s.path,s.independent,s.labels⟩
  obtain ⟨f,up,s⟩ := pick x fun _ _ lt ↦ (ord _ _ lt).1
  obtain ⟨g,v,r⟩ := pick y fun _ _ lt ↦ (ord _ _ lt).2.1
  obtain ⟨k,w,l⟩ := pick z fun _ _ lt ↦ (ord _ _ lt).2.2
  exact ⟨x ∘ f,y ∘ g,z ∘ k,
    ⟨fun _ _ lt ↦ ⟨(ord _ _ (up lt)).1,(ord _ _ (v lt)).2.1,(ord _ _ (w lt)).2.2⟩,
      fun _ _ ↦ ⟨(cyc _ _).1,(cyc _ _).2.1,(cyc _ _).2.2⟩⟩,s,r,l⟩

namespace OrderedSplitters

variable {x : I → X} {t : I → I → X} {a b c : ℕ} (s : OrderedSplitters M x t a b c)

include s

/-- Each splitter is blue to any common signed red neighbour,
in particular to every point of either other part. -/
theorem clear {i j} (lt : i < j) {u d} (rd : Red d)
    (common : ∀ k, M.L (x k) u = d) :
    M.L (t i j) u = 3 ∨ M.L (t i j) u = 4 := by
  obtain ⟨l,r⟩ := s.path i j lt
  have nr : ¬ Red (M.L (t i j) u) := by
    rcases rd with rfl|rfl
    · exact comparable M (.inl rfl) l (common _)
    have e : M.L u (x j) = 1 := by rw [M.L_conv sound.lawful (x j) u,common]; rfl
    exact sameRed M (.inl r) (r.trans e.symm)
  have nz : M.L (t i j) u ≠ 0 := by
    intro eq
    have := (M.eq_zero_iff _ _).mp eq
    subst u
    have k := common i
    have m := common j
    rw [M.L_conv sound.lawful (t i j) (x j),r] at m
    change 2 = d at m
    omega
  have bound : M.L (t i j) u < 5 := M.lt _ _
  unfold Red at nr
  omega

/-- Disjoint intervals produce distinct middle points. -/
theorem disjoint {i j k l} (ij : i < j) (jk : j < k) (kl : k < l) :
    t i j ≠ t k l := by
  intro e
  obtain ⟨p,q⟩ := s.path _ _ ij
  rw [e,(s.labels _ _ _ (ij.trans jk) kl).1] at p
  rw [e,M.L_conv sound.lawful (x j) (t k l),(s.labels _ _ _ jk kl).1,p] at q
  contradiction

/-- Properly nested intervals also produce distinct middle points. -/
theorem nested {i j k l} (ij : i < j) (jk : j < k) (kl : k < l) :
    t i l ≠ t j k := by
  intro e
  obtain ⟨p,q⟩ := s.path _ _ jk
  rw [← e,(s.labels _ _ _ ij (jk.trans kl)).2.1] at p
  rw [← e,M.L_conv sound.lawful (x k) (t i l),(s.labels _ _ _ (ij.trans jk) kl).2.1,p] at q
  contradiction

end OrderedSplitters

namespace SplitLift

variable (I)

private def rank (F : Finset I) (i : I) := (F.filter (· < i)).card

private theorem increasing {i j : I} (ij : i < j) :
    ∀ᶠ F : Finset I in (Ultrafilter.of atTop : Ultrafilter (Finset I)),
      rank I F i < rank I F j := by
  classical
  apply ((eventually_ge_atTop ({i} : Finset I)).filter_mono (Ultrafilter.of_le _)).mono
  intro F sub
  apply Finset.card_lt_card
  constructor
  · intro t h
    have e := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨e.1,e.2.trans ij⟩
  intro le
  exact lt_irrefl i (Finset.mem_filter.mp (le (Finset.mem_filter.mpr
    ⟨sub (Finset.mem_singleton_self i),ij⟩))).2

noncomputable abbrev U := (Ultrafilter.of atTop : Ultrafilter (Finset I))

private noncomputable def lift (x : ℕ → X) (i : I) : Germ (U I : Filter (Finset I)) X :=
  Germ.ofFun (fun F ↦ x (rank I F i))

private theorem keep {x : ℕ → X} (s : SplitOrder M x) :
    SplitOrder (Extension.rep M (U I)) (lift I x) := by
  obtain ⟨t,a,b,c,h⟩ := s
  let w (i j : I) : Germ (U I : Filter (Finset I)) X :=
    Germ.ofFun (fun F ↦ t (rank I F i) (rank I F j))
  refine ⟨w,a,b,c,?_,?_,?_⟩
  · intro i j ij
    exact ⟨Extension.label_eq M (U I) ((increasing I ij).mono fun _ lt ↦ (h.path _ _ lt).1),
      Extension.label_eq M (U I) ((increasing I ij).mono fun _ lt ↦ (h.path _ _ lt).2)⟩
  · intro i j k l ij kl red
    have eq := Extension.labels M (U I) (fun F ↦ t (rank I F i) (rank I F j))
      (fun F ↦ t (rank I F k) (rank I F l))
    obtain ⟨F,e,p,q⟩ := (eq.and ((increasing I ij).and (increasing I kl))).exists
    exact h.independent _ _ _ _ p q (e.symm ▸ red)
  intro i j k ij jk
  have f := (increasing I ij).and (increasing I jk)
  exact ⟨Extension.label_eq M (U I) (f.mono fun _ t ↦ (h.labels _ _ _ t.1 t.2).1),
    Extension.label_eq M (U I) (f.mono fun _ t ↦ (h.labels _ _ _ t.1 t.2).2.1),
    Extension.label_eq M (U I) (f.mono fun _ t ↦ (h.labels _ _ _ t.1 t.2).2.2)⟩

theorem extend (h : ThreeSplitOrders M ℕ) : ThreeSplitOrders (Extension.rep M (U I)) I := by
  obtain ⟨x,y,z,⟨ord,cyc⟩,s,r,l⟩ := h
  refine ⟨lift I x,lift I y,lift I z,⟨?_,?_⟩,keep I s,keep I r,keep I l⟩
  · intro i j ij
    exact ⟨Extension.label_eq M (U I) ((increasing I ij).mono fun _ t ↦ (ord _ _ t).1),
      Extension.label_eq M (U I) ((increasing I ij).mono fun _ t ↦ (ord _ _ t).2.1),
      Extension.label_eq M (U I) ((increasing I ij).mono fun _ t ↦ (ord _ _ t).2.2)⟩
  intro i j
  exact ⟨Extension.label_eq M (U I) (Eventually.of_forall fun _ ↦ (cyc _ _).1),
    Extension.label_eq M (U I) (Eventually.of_forall fun _ ↦ (cyc _ _).2.1),
    Extension.label_eq M (U I) (Eventually.of_forall fun _ ↦ (cyc _ _).2.2)⟩

end SplitLift

theorem representable_iff_splitOrders (I : Type) [LinearOrder I] :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y), ThreeSplitOrders R I := by
  constructor
  · intro ok
    obtain ⟨Y,h,R,ord⟩ := (representable_iff_threeOrders ℕ).mp ok
    exact ⟨_,⟨Germ.const (Classical.choice h)⟩,_,SplitLift.extend I ord.splitNat⟩
  rintro ⟨Y,h,R,_⟩
  exact sound.representable_iff.mpr ⟨Y,h,⟨R⟩⟩

/-- The extra vertices of a diagram are required to satisfy A. For the
three orders below this means blue comparisons with both other parts. -/
def OrderDiagram (M : code.Rep X) (x : I → X) (A : X → Prop) :=
  (∃ t : I → I → X,
    (∀ i j, i < j → A (t i j) ∧ M.L (x i) (t i j) = 1 ∧ M.L (t i j) (x j) = 1) ∧
    (∀ i j k l, i < j → k < l → ¬ Red (M.L (t i j) (t k l))) ∧
    (∀ i j k, i < j → k ≠ i → k ≠ j → ¬ Red (M.L (x k) (t i j)))) ∨
  (∃ (t : I → X) (d e : ℕ), (∀ i, A (t i)) ∧ (∀ i j, ¬ Red (M.L (t i) (t j))) ∧
    d ≠ e ∧ (Red d ∨ Red e) ∧
    ((∀ i j, i ≤ j → M.L (x i) (t j) = d) ∧ (∀ i j, j < i → M.L (x i) (t j) = e) ∨
     Red d ∧ Red e ∧ (∀ i, M.L (x i) (t i) = d) ∧
       (∀ i j, i ≠ j → M.L (x i) (t j) = e)))

namespace Diagram

/-- Pad the order with end intervals and give each position two
neighbours. Both threshold tables use the same central copy. -/
abbrev Pad (I : Type*) := Fin 3 ×ₗ I ×ₗ Fin 3

private def point (i : I) (n : Fin 3) : Pad I := toLex (1,toLex (i,n))

private theorem before {i j : I} (ij : i < j) (n m : Fin 3) :
    point i n < point j m :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,Prod.Lex.toLex_lt_toLex.mpr (.inl ij)⟩)

private theorem within (i : I) {n m : Fin 3} (nm : n < m) :
    point i n < point i m :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,nm⟩)⟩)

private theorem side {i j : I} (ij : i ≤ j) : point i 1 < point j 2 := by
  rcases lt_or_eq_of_le ij with lt|rfl
  · exact before lt _ _
  exact within _ (by decide)

/-- All three comparison labels are blue, or the
labels change at one of the two boundaries, or they are the same red
label everywhere away from the two endpoints. -/
private theorem classify [Nonempty I] {x : Pad I → X} {t : Pad I → Pad I → X}
    {a b c} (s : OrderedSplitters M x t a b c)
    {A : X → Prop} (ok : ∀ i j, i < j → A (t i j)) :
    OrderDiagram M (fun i : I ↦ x (point i 1)) A := by
  let o := Classical.arbitrary I
  let lo : Pad I := toLex (0,toLex (o,0))
  let hi : Pad I := toLex (2,toLex (o,0))
  have bot (i : I) (n : Fin 3) : lo < point i n :=
    Prod.Lex.toLex_lt_toLex.mpr (.inl (show (0 : Fin 3) < 1 by decide))
  have top (i : I) (n : Fin 3) : point i n < hi :=
    Prod.Lex.toLex_lt_toLex.mpr (.inl (show (1 : Fin 3) < 2 by decide))
  have cut₁ (diff : a ≠ b) (red : Red a ∨ Red b) :
      OrderDiagram M (fun i : I ↦ x (point i 1)) A := by
    exact .inr ⟨fun j ↦ t (point j 2) hi,a,b,fun j ↦ ok _ _ (top j 2),
      fun i j ↦ s.independent _ _ _ _ (top i 2) (top j 2),diff,red,.inl
      ⟨fun i j ij ↦ (s.labels _ _ _ (side ij) (top j 2)).1,
       fun i j ji ↦ (s.labels _ _ _ (before ji 2 1) (top i 1)).2.1⟩⟩
  have cut₂ (diff : b ≠ c) (red : Red b ∨ Red c) :
      OrderDiagram M (fun i : I ↦ x (point i 1)) A := by
    exact .inr ⟨fun j ↦ t lo (point j 2),b,c,fun j ↦ ok _ _ (bot j 2),
      fun i j ↦ s.independent _ _ _ _ (bot i 2) (bot j 2),diff,red,.inl
      ⟨fun i j ij ↦ (s.labels _ _ _ (bot i 1) (side ij)).2.1,
       fun i j ji ↦ (s.labels _ _ _ (bot j 2) (before ji 2 1)).2.2⟩⟩
  by_cases rb : Red b
  · by_cases ab : a = b
    · by_cases bc : b = c
      · subst a c
        have off (i j : I) (k l : Fin 3) (kl : k < l) (ne : i ≠ j) :
            M.L (x (point i 1)) (t (point j k) (point j l)) = b := by
          rcases lt_or_gt_of_ne ne with lt|gt
          · exact (s.labels _ _ _ (before lt 1 k) (within _ kl)).1
          exact (s.labels _ _ _ (within _ kl) (before gt l 1)).2.2
        rcases rb with rfl|rfl
        · have lt (i : I) : point i 0 < point i 1 := within _ (by decide)
          refine .inr ⟨fun j ↦ t (point j 0) (point j 1),2,1,fun j ↦ ok _ _ (lt j),
            fun i j ↦ s.independent _ _ _ _ (lt i) (lt j),by decide,.inr (.inl rfl),.inr
              ⟨.inr rfl,.inl rfl,?_,fun _ _ ne ↦ off _ _ _ _ (by decide) ne⟩⟩
          intro i
          rw [M.L_conv sound.lawful (t (point i 0) (point i 1)) (x (point i 1)),
            (s.path _ _ (lt i)).2]
          rfl
        have lt (i : I) : point i 1 < point i 2 := within _ (by decide)
        exact .inr ⟨fun j ↦ t (point j 1) (point j 2),1,2,fun j ↦ ok _ _ (lt j),
          fun i j ↦ s.independent _ _ _ _ (lt i) (lt j),by decide,.inl (.inl rfl),.inr
            ⟨.inl rfl,.inr rfl,fun i ↦ (s.path _ _ (lt i)).1,
              fun _ _ ne ↦ off _ _ _ _ (by decide) ne⟩⟩
      exact cut₂ bc (.inl rb)
    exact cut₁ ab (.inr rb)
  by_cases ra : Red a
  · exact cut₁ (fun e ↦ rb (e ▸ ra)) (.inl ra)
  by_cases rc : Red c
  · exact cut₂ (fun e ↦ rb (e.symm ▸ rc)) (.inr rc)
  refine .inl ⟨fun i j ↦ t (point i 1) (point j 1),
    fun _ _ ij ↦ ⟨ok _ _ (before ij 1 1),s.path _ _ (before ij 1 1)⟩,
    fun _ _ _ _ ij kl ↦ s.independent _ _ _ _ (before ij 1 1) (before kl 1 1),?_⟩
  intro i j k ij ki kj
  rcases lt_or_gt_of_ne ki with lt|gt
  · rw [(s.labels _ _ _ (before lt 1 1) (before ij 1 1)).1]; exact ra
  rcases lt_or_gt_of_ne kj with lt|gt'
  · rw [(s.labels _ _ _ (before gt 1 1) (before lt 1 1)).2.1]; exact rb
  rw [(s.labels _ _ _ (before ij 1 1) (before gt' 1 1)).2.2]; exact rc

end Diagram

/-- Blue comparisons with every point of both chains. -/
def BlueToBoth (M : code.Rep X) (y z : I → X) (u : X) :=
  ∀ i, (M.L u (y i) = 3 ∨ M.L u (y i) = 4) ∧ (M.L u (z i) = 3 ∨ M.L u (z i) = 4)

/-- Each part admits either an induced subdivision of the complete
graph, a two-label comparison table with a red side, or a complete
red biclique with the diagonal reversed. All the extra vertices see
the two remaining parts in blue. -/
def ThreeOrderDiagrams (M : code.Rep X) (I : Type*) [LinearOrder I] :=
  ∃ x y z : I → X, OrderedParts M x y z ∧
    OrderDiagram M x (BlueToBoth M y z) ∧ OrderDiagram M y (BlueToBoth M z x) ∧
    OrderDiagram M z (BlueToBoth M x y)

open Diagram in
theorem ThreeSplitOrders.diagrams [Nonempty I] (h : ThreeSplitOrders M (Pad I)) :
    ThreeOrderDiagrams M I := by
  obtain ⟨x,y,z,⟨ord,cyc⟩,sx,sy,sz⟩ := h
  let g (i : I) := point i 1
  have go (p q r : Pad I → X) (s : SplitOrder M p) (pq : ∀ i j, M.L (p i) (q j) = 1)
      (rp : ∀ i j, M.L (r i) (p j) = 1) :
      OrderDiagram M (p ∘ g) (BlueToBoth M (q ∘ g) (r ∘ g)) := by
    obtain ⟨t,a,b,c,m⟩ := s
    apply classify m
    intro i j ij k
    refine ⟨m.clear ij (.inl rfl) (fun l ↦ pq l (g k)),
      m.clear ij (.inr rfl) (fun l ↦ ?_)⟩
    rw [Function.comp_apply,M.L_conv sound.lawful (r (g k)) (p l),rp]
    rfl
  have a i j := (cyc i j).1
  have b i j := (cyc i j).2.1
  have c i j := (cyc i j).2.2
  exact ⟨x ∘ g,y ∘ g,z ∘ g,
    ⟨fun _ _ ij ↦ ord _ _ (before ij 1 1),fun _ _ ↦ cyc _ _⟩,
    go _ _ _ sx a c,go _ _ _ sy b a,go _ _ _ sz c b⟩

theorem representable_iff_orderDiagrams (I : Type) [LinearOrder I] [Nonempty I] :
    Representable (ComplexAlgebra ra79) ↔
      ∃ (Y : Type) (_ : Nonempty Y) (R : code.Rep Y), ThreeOrderDiagrams R I := by
  constructor
  · intro ok
    obtain ⟨Y,h,R,ord⟩ := (representable_iff_splitOrders (Diagram.Pad I)).mp ok
    exact ⟨Y,h,R,ord.diagrams⟩
  rintro ⟨Y,h,R,_⟩
  exact sound.representable_iff.mpr ⟨Y,h,⟨R⟩⟩

end RACatalog.S0N2.RA79
