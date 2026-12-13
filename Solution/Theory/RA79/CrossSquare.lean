/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathDegree
public import Solution.Theory.RA79.PathDomino
public import Solution.Theory.RA79.PathLeaf
public import Solution.Theory.RA79.PathExtension
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Extending a square in the reduced graph

Assume there is no induced six-cycle. Two vertices on a side have
distinct neighbourhoods, so on each side of a square we may choose
a neighbour of just one of them. Each of these two new vertices has
another neighbour by the intersection rule. The resulting pattern
contradicts the leaf or extension test.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b c : ℕ}

theorem adj.flip {i : Vertex M b} {j : Vertex M c} (a : adj i j) : adj j i := by
  obtain ⟨P,p,Q,q,r⟩ := a
  exact ⟨Q,q,P,p,r.symm⟩

theorem HasSix.swap (k : Blue b) (a : HasSix M (7 - b)) : HasSix M b := by
  obtain ⟨u,v,e⟩ := a
  rcases k with rfl|rfl <;> refine ⟨v,u,fun i j ↦ ?_⟩ <;>
    exact ⟨fun t ↦ ((e j i).mp t.flip).symm,fun n ↦ ((e j i).mpr n.symm).flip⟩

variable {C K A J : Vertex M b} {D L B W T : Vertex M (7 - b)}

private theorem six (cd : adj C D) (cl : adj C L) (cb : ¬ adj C B)
    (kd : adj K D) (kl : ¬ adj K L) (kb : adj K B)
    (ad : ¬ adj A D) (al : adj A L) (ab : adj A B) : HasSix M b := by
  refine ⟨![C,K,A],![B,L,D],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cd,cl,cb,kd,kl,kb,ad,al,ab]

private theorem domino (k : Blue b)
    (cd : adj C D) (cl : adj C L) (cb : ¬ adj C B)
    (kd : adj K D) (kl : adj K L) (kb : adj K B)
    (ad : ¬ adj A D) (al : adj A L) (ab : adj A B)
    : False := by
  obtain ⟨U,pC⟩ := inhabited C
  obtain ⟨_,pK⟩ := inhabited K
  obtain ⟨_,pA⟩ := inhabited A
  obtain ⟨_,pD⟩ := inhabited D
  obtain ⟨_,pL⟩ := inhabited L
  obtain ⟨_,pB⟩ := inhabited B
  exact PathTests.domino k pC.1 pK.1 pA.1 pD.1 pL.1 pB.1
    ((adj_iff k pC pD).mp cd) ((adj_iff k pC pL).mp cl)
    (mt (adj_iff k pC pB).mpr cb)
    ((adj_iff k pK pD).mp kd) ((adj_iff k pK pL).mp kl)
    ((adj_iff k pK pB).mp kb)
    (mt (adj_iff k pA pD).mpr ad) ((adj_iff k pA pL).mp al)
    ((adj_iff k pA pB).mp ab)

private theorem leaf (k : Blue b)
    (cd : adj C D) (cl : adj C L) (cb : adj C B) (cw : ¬ adj C W)
    (kd : adj K D) (kl : adj K L) (kb : ¬ adj K B) (kw : ¬ adj K W)
    (ad : adj A D) (al : ¬ adj A L) (ab : ¬ adj A B) (aw : adj A W)
    (jd : ¬ adj J D) (jl : ¬ adj J L) (jb : adj J B) (jw : ¬ adj J W)
    (sub : J.val ⊆ C.val) : False := by
  obtain ⟨U,pC⟩ := inhabited C
  obtain ⟨_,pK⟩ := inhabited K
  obtain ⟨_,pA⟩ := inhabited A
  obtain ⟨_,pJ⟩ := inhabited J
  obtain ⟨_,pD⟩ := inhabited D
  obtain ⟨_,pL⟩ := inhabited L
  obtain ⟨_,pB⟩ := inhabited B
  obtain ⟨_,pW⟩ := inhabited W
  have : Nonempty X := ⟨(read M U U).exists.choose⟩
  rw [← pJ.2,← pC.2] at sub
  have miss := comparable_neighbours k (jointSeparation M k) pJ.1 pC.1 sub
  exact PathTests.leaf k pC.1 pK.1 pA.1 pJ.1 pD.1 pL.1 pB.1 pW.1
    ((adj_iff k pC pD).mp cd) ((adj_iff k pC pL).mp cl)
    ((adj_iff k pC pB).mp cb) (mt (adj_iff k pC pW).mpr cw)
    ((adj_iff k pK pD).mp kd) ((adj_iff k pK pL).mp kl)
    (mt (adj_iff k pK pB).mpr kb) (mt (adj_iff k pK pW).mpr kw)
    ((adj_iff k pA pD).mp ad) (mt (adj_iff k pA pL).mpr al)
    (mt (adj_iff k pA pB).mpr ab) ((adj_iff k pA pW).mp aw)
    (mt (adj_iff k pJ pD).mpr jd) (mt (adj_iff k pJ pL).mpr jl)
    ((adj_iff k pJ pB).mp jb) (mt (adj_iff k pJ pW).mpr jw)
    (fun t ↦ jointRed_iff.mp t.symm miss)

private theorem extension (k : Blue b)
    (cd : adj C D) (cl : adj C L) (cb : adj C B) (cw : ¬ adj C W) (ct : ¬ adj C T)
    (kd : adj K D) (kl : adj K L) (kb : ¬ adj K B) (kw : ¬ adj K W) (kt : ¬ adj K T)
    (ad : adj A D) (al : ¬ adj A L) (ab : ¬ adj A B) (aw : adj A W) (ax : ¬ adj A T)
    (jd : ¬ adj J D) (jl : ¬ adj J L) (jb : adj J B) (jw : ¬ adj J W) (jt : adj J T)
    : False := by
  obtain ⟨U,pC⟩ := inhabited C
  obtain ⟨_,pK⟩ := inhabited K
  obtain ⟨_,pA⟩ := inhabited A
  obtain ⟨_,pJ⟩ := inhabited J
  obtain ⟨_,pD⟩ := inhabited D
  obtain ⟨_,pL⟩ := inhabited L
  obtain ⟨_,pB⟩ := inhabited B
  obtain ⟨_,pW⟩ := inhabited W
  obtain ⟨_,pT⟩ := inhabited T
  exact PathTests.extension k pC.1 pK.1 pA.1 pJ.1 pD.1 pL.1 pB.1 pW.1 pT.1
    ((adj_iff k pC pD).mp cd) ((adj_iff k pC pL).mp cl)
    ((adj_iff k pC pB).mp cb) (mt (adj_iff k pC pW).mpr cw)
    (mt (adj_iff k pC pT).mpr ct)
    ((adj_iff k pK pD).mp kd) ((adj_iff k pK pL).mp kl)
    (mt (adj_iff k pK pB).mpr kb) (mt (adj_iff k pK pW).mpr kw)
    (mt (adj_iff k pK pT).mpr kt)
    ((adj_iff k pA pD).mp ad) (mt (adj_iff k pA pL).mpr al)
    (mt (adj_iff k pA pB).mpr ab) ((adj_iff k pA pW).mp aw)
    (mt (adj_iff k pA pT).mpr ax)
    (mt (adj_iff k pJ pD).mpr jd) (mt (adj_iff k pJ pL).mpr jl)
    ((adj_iff k pJ pB).mp jb) (mt (adj_iff k pJ pW).mpr jw)
    ((adj_iff k pJ pT).mp jt)

theorem adj_mem (k : Blue b) {U : Ultrafilter X} (u : U ∈ probes D) :
    adj C D ↔ U ∈ C.val := by
  obtain ⟨_,h⟩ := inhabited C
  rw [adj_iff k h u,← h.2]
  exact ⟨fun r ↦ ⟨u.1,r⟩,fun t ↦ t.2⟩

theorem adj.mono (k : Blue b) (e : adj C D) (s : C.val ⊆ K.val) : adj K D := by
  obtain ⟨_,u⟩ := inhabited D
  exact (adj_mem k u).mpr (s ((adj_mem k u).mp e))

theorem neighbours_differ (k : Blue b) (n : C ≠ K) :
    ∃ B : Vertex M (7 - b), (adj C B ∧ ¬ adj K B) ∨ (adj K B ∧ ¬ adj C B) := by
  by_contra! h
  apply n
  exact reduced k fun j ↦ ⟨(h j).1,(h j).2⟩

private theorem other (k : Blue b) (cd : adj C D) (cl : adj C L)
    (kd : adj K D) (kl : adj K L) (al : ¬ adj A L) (n : C ≠ K) :
    ∃ W : Vertex M (7 - b), adj A W ∧ W ≠ D := by
  by_contra! h
  have ac : A.val ⊆ C.val := subset_of_adj k fun w t ↦ (h w t).symm ▸ cd
  have ak : A.val ⊆ K.val := subset_of_adj k fun w t ↦ (h w t).symm ▸ kd
  obtain ⟨_,u⟩ := inhabited L
  apply al
  rw [adj_mem k u,← vertex_inter k ac ak n]
  exact ⟨(adj_mem k u).mp cl,(adj_mem k u).mp kl⟩

private theorem saturated (k : Blue b) (no : ¬ HasSix M b)
    (cd : adj C D) (cl : adj C L) (cb : adj C B) (dl : D ≠ L)
    (db : D ≠ B) (lb : L ≠ B) (wd : W ≠ D) (wl : W ≠ L) (wb : W ≠ B) : ¬ adj C W := by
  intro cw
  have t := k
  rcases t with rfl|rfl <;>
    exact no_four_neighbours (br k) (fun z ↦ no (z.swap k))
      cd.flip cl.flip cb.flip cw.flip dl db wd.symm lb wl.symm wb.symm

private theorem arm (k : Blue b) (no : ¬ HasSix M b) (cd : adj C D) (cl : adj C L)
    (cb : adj C B) (kd : adj K D) (kl : adj K L) (kb : ¬ adj K B)
    (ad : adj A D) (al : ¬ adj A L) (ab : ¬ adj A B) :
    ∃ W : Vertex M (7 - b), adj A W ∧ ¬ adj C W ∧ ¬ adj K W := by
  obtain ⟨W,aw,wd⟩ := other k cd cl kd kl al (fun e ↦ kb (e ▸ cb))
  have cw : ¬ adj C W := saturated k no cd cl cb (fun e ↦ al (e ▸ ad))
    (fun e ↦ kb (e ▸ kd)) (fun e ↦ kb (e ▸ kl)) wd (fun e ↦ al (e ▸ aw))
    (fun e ↦ ab (e ▸ aw))
  exact ⟨W,aw,cw,fun kw ↦ domino k cl cd cw kl kd kw al ad aw⟩

private theorem squareWithDifferences (k : Blue b) (no : ¬ HasSix M b)
    (cd : adj C D) (cl : adj C L) (cb : adj C B)
    (kd : adj K D) (kl : adj K L) (kb : ¬ adj K B)
    (ad : adj A D) (al : ¬ adj A L) : False := by
  have ab : ¬ adj A B := fun e ↦ domino k kl kd kb cl cd cb al ad e
  obtain ⟨W,aw,cw,kw⟩ := arm k no cd cl cb kd kl kb ad al ab
  have otherSide : ∃ J : Vertex M b, adj J B ∧ ¬ adj J D ∧ ¬ adj J L := by
    have t := k
    rcases t with rfl|rfl <;>
      obtain ⟨J,j,x,y⟩ := arm (br k) (fun r ↦ no (r.swap k)) cd.flip kd.flip ad.flip
        cl.flip kl.flip (fun r ↦ al r.flip) cb.flip (fun r ↦ kb r.flip) (fun r ↦ ab r.flip) <;>
      exact ⟨J,j.flip,fun r ↦ x r.flip,fun r ↦ y r.flip⟩
  obtain ⟨J,jb,jd,jl⟩ := otherSide
  have jw : ¬ adj J W := fun e ↦ no (six cd cb cw ad ab aw jd jb e)
  by_cases s : ∀ T : Vertex M (7 - b), adj J T → adj C T
  · exact leaf k cd cl cb cw kd kl kb kw ad al ab aw jd jl jb jw (subset_of_adj k s)
  push Not at s
  obtain ⟨T,jt,ct⟩ := s
  have kt : ¬ adj K T := fun e ↦ no (six cd cb ct kd kb e jd jb jt)
  have ax : ¬ adj A T := fun e ↦ no (six cd cb ct ad ab e jd jb jt)
  exact extension k cd cl cb cw ct kd kl kb kw kt ad al ab aw ax jd jl jb jw jt

/-- Two distinct vertices on one side have at most one common neighbour,
provided there is no chordless six-cycle. -/
theorem no_square (k : Blue b) (no : ¬ HasSix M b)
    (cd : adj C D) (cl : adj C L) (kd : adj K D) (kl : adj K L)
    (x : C ≠ K) (y : D ≠ L) : False := by
  have diff : ∃ A : Vertex M b, (adj A D ∧ ¬ adj A L) ∨ (adj A L ∧ ¬ adj A D) := by
    have t := k
    rcases t with rfl|rfl <;> obtain ⟨A,u|u⟩ := neighbours_differ (br k) y
    all_goals first
      | exact ⟨A,.inl ⟨u.1.flip,fun r ↦ u.2 r.flip⟩⟩
      | exact ⟨A,.inr ⟨u.1.flip,fun r ↦ u.2 r.flip⟩⟩
  obtain ⟨A,a⟩ := diff
  obtain ⟨B,g⟩ := neighbours_differ k x
  rcases g with ⟨cb,kb⟩|⟨kb,cb⟩ <;> rcases a with ⟨ad,al⟩|⟨al,ad⟩
  · exact squareWithDifferences k no cd cl cb kd kl kb ad al
  · exact squareWithDifferences k no cl cd cb kl kd kb al ad
  · exact squareWithDifferences k no kd kl kb cd cl cb ad al
  exact squareWithDifferences k no kl kd kb cl cd cb al ad

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
