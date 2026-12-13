/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathSpider
public import Solution.Theory.RA79.PathBoth
public import Solution.Theory.RA79.PathDouble
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Three incomparable neighbours give a chordless six-cycle

Each of the three neighbours has a private neighbour relative to
the other two. The spider test then supplies the remaining vertex
of the six-cycle.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {P Q R L U V : Ultrafilter X}

/-- The bipartite graph contains the six-cycle with its three chords missing. -/
def HasSix (M : code.Rep X) (b : ℕ) :=
  ∃ f : Fin 3 → Vertex M b, ∃ g : Fin 3 → Vertex M (7 - b), ∀ i j, adj (f i) (g j) ↔ i ≠ j

private theorem six (k : Blue b) (p : AtEnd M b P) (q : AtEnd M b Q) (r : AtEnd M b R)
    (l : AtEnd M (7 - b) L) (u : AtEnd M (7 - b) U) (v : AtEnd M (7 - b) V)
    (pl : ¬ JointRed M P L) (pu : JointRed M P U) (pv : JointRed M P V)
    (ql : JointRed M Q L) (qu : ¬ JointRed M Q U) (qv : JointRed M Q V)
    (rl : JointRed M R L) (ru : JointRed M R U) (rv : ¬ JointRed M R V) :
    HasSix M b := by
  have e {H T : Ultrafilter X} (h : AtEnd M b H) (t : AtEnd M (7 - b) T) :
      adj (vertex h) (vertex t) ↔ JointRed M H T := adj_iff k (mem_vertex h) (mem_vertex t)
  refine ⟨![vertex p,vertex q,vertex r],![vertex l,vertex u,vertex v],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [e,pl,pu,pv,ql,qu,qv,rl,ru,rv]

private theorem common (k : Blue b) (no : ¬ HasSix M b)
    (p : AtEnd M b P) (q : AtEnd M b Q) (l : AtEnd M (7 - b) L)
    (u : AtEnd M (7 - b) U) (v : AtEnd M (7 - b) V)
    (pl : JointRed M P L) (ql : JointRed M Q L)
    (pu : JointRed M P U) (qu : ¬ JointRed M Q U) (pv : ¬ JointRed M P V) (qv : JointRed M Q V) :
    neighbours M (7 - b) U ∩ neighbours M (7 - b) V ⊆ neighbours M (7 - b) L := by
  rintro T ⟨⟨t,e⟩,_,f⟩
  refine ⟨t,?_⟩
  rw [bd k] at t
  by_contra n
  exact no (six k p q t v u l pv pu pl qv qu ql f.symm e.symm fun j ↦ n j.symm)

private theorem privateNeighbour (k : Blue b)
    (p : AtEnd M b P) (q : AtEnd M b Q) (r : AtEnd M b R) (l : AtEnd M (7 - b) L)
    (pl : JointRed M P L) (ql : JointRed M Q L) (rl : JointRed M R L)
    (pq : ¬ neighbours M b P ⊆ neighbours M b Q)
    (pr : ¬ neighbours M b P ⊆ neighbours M b R)
    (qp : ¬ neighbours M b Q ⊆ neighbours M b P) :
    ∃ U, AtEnd M (7 - b) U ∧ JointRed M P U ∧ ¬ JointRed M Q U ∧ ¬ JointRed M R U := by
  obtain ⟨A,⟨a,pa⟩,na⟩ := Set.not_subset.mp pq
  obtain ⟨B,⟨g,pb⟩,nb⟩ := Set.not_subset.mp pr
  obtain ⟨C,⟨c,qc⟩,nc⟩ := Set.not_subset.mp qp
  have qa : ¬ JointRed M Q A := fun t ↦ na ⟨a,t⟩
  have rb : ¬ JointRed M R B := fun t ↦ nb ⟨g,t⟩
  have cp : ¬ JointRed M C P := fun t ↦ nc ⟨c,t.symm⟩
  by_cases ra : JointRed M R A
  · by_cases qb : JointRed M Q B
    · have pp : AtEnd M (7 - (7 - b)) P := by rwa [bd k]
      have qq : AtEnd M (7 - (7 - b)) Q := by rwa [bd k]
      have rr : AtEnd M (7 - (7 - b)) R := by rwa [bd k]
      by_cases rc : JointRed M R C
      · exact (PathTests.double (br k) l c a g pp qq rr pl.symm ql.symm rl.symm
          cp qc.symm rc.symm pa.symm (fun j ↦ qa j.symm) ra.symm
          pb.symm qb.symm (fun j ↦ rb j.symm)).elim
      exact (PathTests.both (br k) l c g a qq rr pp ql.symm rl.symm pl.symm
        qc.symm (fun j ↦ rc j.symm) cp qb.symm (fun j ↦ rb j.symm) pb.symm
        (fun j ↦ qa j.symm) ra.symm pa.symm).elim
    exact ⟨B,g,pb,qb,rb⟩
  exact ⟨A,a,pa,qa,ra⟩

theorem six_of_incomparable (k : Blue b)
    (p : AtEnd M b P) (q : AtEnd M b Q) (r : AtEnd M b R) (l : AtEnd M (7 - b) L)
    (pl : JointRed M P L) (ql : JointRed M Q L) (rl : JointRed M R L)
    (pq : ¬ neighbours M b P ⊆ neighbours M b Q) (qp : ¬ neighbours M b Q ⊆ neighbours M b P)
    (pr : ¬ neighbours M b P ⊆ neighbours M b R) (rp : ¬ neighbours M b R ⊆ neighbours M b P)
    (qr : ¬ neighbours M b Q ⊆ neighbours M b R) (rq : ¬ neighbours M b R ⊆ neighbours M b Q) :
    HasSix M b := by
  by_contra no
  obtain ⟨A,a,pa,qa,ra⟩ := privateNeighbour k p q r l pl ql rl pq pr qp
  obtain ⟨B,g,qb,pb,rb⟩ := privateNeighbour k q p r l ql pl rl qp qr pq
  obtain ⟨C,c,rc,pc,qc⟩ := privateNeighbour k r p q l rl pl ql rp rq pr
  exact PathTests.spider (br k) l a g c (by rw [bd k]; exact p) (by rw [bd k]; exact q)
    (by rw [bd k]; exact r) pl.symm ql.symm rl.symm
    pa.symm (fun j ↦ qa j.symm) (fun j ↦ ra j.symm)
    (fun j ↦ pb j.symm) qb.symm (fun j ↦ rb j.symm)
    (fun j ↦ pc j.symm) (fun j ↦ qc j.symm) rc.symm
    (common k no p q l a g pl ql pa qa pb qb)
    (common k no p r l a c pl rl pa ra pc rc)
    (common k no q r l g c ql rl qb rb qc rc)

variable {i j m : Vertex M b} {l : Vertex M (7 - b)}

theorem vertex_width (k : Blue b) (no : ¬ HasSix M b)
    (il : adj i l) (jl : adj j l) (ml : adj m l) :
    (i.val ⊆ j.val ∨ j.val ⊆ i.val) ∨ (i.val ⊆ m.val ∨ m.val ⊆ i.val) ∨
    (j.val ⊆ m.val ∨ m.val ⊆ j.val) := by
  obtain ⟨P,p⟩ := inhabited i
  obtain ⟨Q,q⟩ := inhabited j
  obtain ⟨R,r⟩ := inhabited m
  obtain ⟨L,s⟩ := inhabited l
  rw [← p.2,← q.2,← r.2]
  by_contra! bad
  exact no (six_of_incomparable k p.1 q.1 r.1 s.1
    ((adj_iff k p s).mp il) ((adj_iff k q s).mp jl) ((adj_iff k r s).mp ml)
    bad.1.1 bad.1.2 bad.2.1.1 bad.2.1.2 bad.2.2.1 bad.2.2.2)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
