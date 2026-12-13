/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LowEndpoints
public import Solution.Theory.RA79.Eleven

/-!
# At most ten unsigned supports if neither end admits a fixed anchor

A splitter t between two high samples x,y accounts for all edges
outside four low supports. A repeated edge uses up some of that
capacity because the two paths through t have to hit every copy.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal Filter Finset
variable {X : Type*} {M : code.Rep X} {b : ℕ}

private theorem incidenceBudget {I : Type*} [Fintype I] [DecidableEq I]
    (n : Fintype.card I = 11)
    (A T R W E P : Finset I) (a : A.card ≤ 2) (t : T.card ≤ 2)
    (r : R.card ≤ 4) (w : W.card ≤ 4)
    (all : univ ⊆ A ∪ T ∪ (R ∪ W)) (external : univ ⊆ A ∪ (E ∪ T))
    (pin : P ⊆ E) (both : P ⊆ T ∪ (R ∩ W)) : 6 + P.card ≤ E.card := by
  have l := (card_le_card all).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (le_refl _)))
  have h := (card_le_card external).trans (card_union_le _ _)
  rw [card_univ,n] at l h
  have u := card_union_add_card_inter R W
  have v := card_union_add_card_inter E T
  have sub : P ⊆ (E ∩ T) ∪ (R ∩ W) := by
    intro i m
    exact mem_union.mpr ((mem_union.mp (both m)).imp_left fun b ↦ mem_inter.mpr ⟨pin m,b⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  omega

section
variable [Nonempty X] [Fintype (Index M b)] [Fintype (Index M (7 - b))]
    [DecidableEq (Index M (7 - b))]
    (k : Blue b) (no : ¬ FixedAnchor M b) (low : ¬ FixedAnchor M (7 - b))

include no low in
private theorem denseRows (n : Fintype.card (Index M b) = 11) (a : Index M b) :
    ∃ S, endpoints k M a ⊆ S ∧ S.card ≤ (endpoints k M a).card + 2 ∧
      6 + (parallelRows (endpoints k M) a).card ≤ (internalRows (endpoints k M) S).card := by
  classical
  let H := ends k M
  let L := ends (br k) M
  let G := endpoints k M
  let f := aim (br k) (.inl rfl) (pick a)
  let g := aim (br k) (.inr rfl) (pick a)
  let P (x : X) := H x = {aim k (.inl rfl) (pick a),aim k (.inr rfl) (pick a)} ∧
    target (M := M) (br k) (.inl rfl) x = f ∧ target (M := M) (br k) (.inr rfl) x = g
  have largeP : ∀ᶠ r in U X, P ((pick a).val r) := by
    apply ((aim_eq k (.inl rfl) (pick a)).and ((aim_eq k (.inr rfl) (pick a)).and
      ((aim_eq (br k) (.inl rfl) (pick a)).and (aim_eq (br k) (.inr rfl) (pick a))))).mono
    rintro r ⟨u,v,w⟩
    exact ⟨by simp only [H,ends,u,v],w⟩
  choose A B p q cover using fun i : Index M b ↦ outsideSupport k i
  obtain ⟨x,y,t,l,w,r,s,px,py,yr,xl,yt,rl,lt,tw,ws,tx,wy,sx,test⟩ :=
    markedSix p q ((far a).fresh k) (P := P) largeP
  have hx : H x = H y := px.1.trans py.1.symm
  have lx : L x = G a := by simp only [L,ends,px.2.1,px.2.2,G,endpoints,f,g]
  have ly : L y = G a := by simp only [L,ends,py.2.1,py.2.2,G,endpoints,f,g]
  let S := G a ∪ L t
  let R := H r ∪ H l
  let W := H w ∪ H s
  have small (z) : (H z).card ≤ 2 := card_le_two
  refine ⟨S,subset_union_left, (card_union_le _ _).trans (Nat.add_le_add (le_refl _)
    (show (L t).card ≤ 2 from card_le_two)),?_⟩
  apply incidenceBudget n (H x) (H t) R W _ _ (small x) (small t)
    ((card_union_le _ _).trans (Nat.add_le_add (small r) (small l)))
    ((card_union_le _ _).trans (Nat.add_le_add (small w) (small s)))
  · intro i _
    obtain ⟨z,m,u,v⟩ := test i
    have h : i ∈ H z := (memEnds k no).mpr ((cover i z).resolve_right fun e ↦ e.elim u v)
    simp only [mem_insert,mem_singleton] at m
    simp only [R,W,mem_union]
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> tauto
  · intro i _
    simp only [mem_union]
    by_cases hit : i ∈ H x ∨ i ∈ H t
    · tauto
    push Not at hit
    right
    left
    refine mem_filter.mpr ⟨mem_univ _,fun j e ↦ ?_⟩
    obtain ⟨C,_,c,h,_⟩ := (linked k low e).cut k
    by_contra miss
    have m := not_or.mp (mt mem_union.mpr miss)
    have forced {z} (u : i ∉ H z) (v : j ∉ L z) : C z :=
      ((h z).resolve_left (mt (memEnds k no).mpr u)).resolve_left (mt (memEnds _ low).mpr v)
    exact c.forbids yt tx (forced (hx ▸ hit.1) (ly ▸ m.1)) (forced hit.2 m.2)
      (forced hit.1 (lx ▸ m.1))
  · intro i m
    have e : G i = G a := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_univ _,e.subset.trans (show G a ⊆ S from subset_union_left)⟩
  · intro i m
    have e : G i = G a := (mem_filter.mp m).2
    have fi : f ∈ G i := by rw [e]; exact mem_insert_self _ _
    have gi : g ∈ G i := by rw [e]; exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨C,_,c,h,_⟩ := (linked k low fi).cut k
    obtain ⟨D,_,d,u,_⟩ := (linked k low gi).cut k
    apply mem_union.mpr
    refine or_iff_not_imp_left.mpr fun mt' ↦ mem_inter.mpr ⟨?_,?_⟩
    · have force {z} (v : i ∉ H z) (nz : ¬ f.val z) : C z :=
        ((h z).resolve_left (mt (memEnds _ no).mpr v)).resolve_left nz
      by_contra missR
      have b := not_or.mp (mt mem_union.mpr missR)
      exact c.forbids rl lt
        (force b.1 (by rw [← py.2.1]; exact miss _ _ yr))
        (force b.2 (by rw [← px.2.1]; exact miss _ _ xl))
        (force mt' (by rw [← py.2.1]; exact miss _ _ yt))
    · have force {z} (v : i ∉ H z) (nz : ¬ g.val z) : D z :=
        ((u z).resolve_left (mt (memEnds _ no).mpr v)).resolve_left nz
      by_contra missW
      have b := not_or.mp (mt mem_union.mpr missW)
      exact d.forbids tw ws
        (force mt' (by rw [← px.2.2]; exact miss _ _ (rev (.inl rfl) tx)))
        (force b.1 (by rw [← py.2.2]; exact miss _ _ (rev (.inl rfl) wy)))
        (force b.2 (by rw [← px.2.2]; exact miss _ _ (rev (.inl rfl) sx)))

end
/-- Without a fixed anchor at either end, ten unsigned supports per
end suffice to list the entire range of possibilities. -/
theorem atMostTen [Nonempty X] (k : Blue b) (no : ¬ FixedAnchor M b)
    (low : ¬ FixedAnchor M (7 - b)) :
    Finite (Index M b) ∧ Nat.card (Index M b) ≤ 10 := by
  classical
  obtain ⟨fin,bound⟩ := atMostEleven k no low
  have := finiteOfNoFixed (br k) low
  let := Fintype.ofFinite (Index M b)
  let := Fintype.ofFinite (Index M (7 - b))
  refine ⟨fin,?_⟩
  by_contra! bad
  have n : Fintype.card (Index M b) = 11 := by rw [← Nat.card_eq_fintype_card]; omega
  have graph : DenseFour (endpoints k M) :=
    ⟨n,endpointSize k,endpointDegree k no low,denseRows k no low n⟩
  exact graph.impossible

end RACatalog.S0N2.RA79.UnsignedEnd
