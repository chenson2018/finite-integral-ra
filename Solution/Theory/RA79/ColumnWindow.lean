/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Window
public import Solution.Theory.RA79.EndReturnColumn

/-!
# Partial matching of red signs in the array of ordered samples

A row and a column with a blue entry restrict the labels on every
intermediate probe. For two red signs to be paired, it suffices to
see three cells of a two-by-two array of labels. The blue edges in
the interior of the corresponding window follow automatically.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {k r s t : ℕ} {B A : Probe M}

/-- In each pair, read the row B first, the intermediate probe
second and the column A last. The three required pairs are
(k,r), (s,r), (s,k). -/
def Corner (B A : Probe M) (k r s : ℕ) :=
  (∃ G : Probe M, B.L G = k ∧ G.L A = r) ∧
  (∃ C : Probe M, Far C k ∧ B.L C = s ∧ C.L A = r) ∧
  (∃ D : Probe M, Far D k ∧ B.L D = s ∧ D.L A = k)

/-- The two outer endpoints can be sampled in common for any
finite number of such corners. -/
theorem Corner.windows (p : Corner B A k r s) (u : Red r) (v : Red s) :
    ∀ᶠ i in U X, ∀ᶠ j in U X, Window M k (A.val j) (B.val i) (3-r) s := by
  obtain ⟨⟨G,bg,ga⟩,⟨C,hc,bc,ca⟩,⟨D,hd,bd,da⟩⟩ := p
  apply ((labels B G).and ((labels B C).and (labels B D))).mono
  rintro i ⟨e,f,h⟩
  obtain ⟨m,gm,mg⟩ := (e.and (labels G A)).exists
  obtain ⟨n,cn,nc,gc⟩ := (f.and ((labels C A).and (hc {G.val m}))).exists
  obtain ⟨o,dq,qd,cd⟩ := (h.and ((labels D A).and (hd {C.val n}))).exists
  apply (mg.and (nc.and qd)).mono
  rintro j ⟨a,b,d⟩
  have ag := rev u (a.trans ga)
  have ac := rev u (b.trans ca)
  exact ⟨G.val m,C.val n,D.val o,gm.trans bg,
    (gc _ (Finset.mem_singleton_self _)).resolve_left (comparable M (rr u) ag ac),
    (cd _ (Finset.mem_singleton_self _)).resolve_left
      (comparable M v (cn.trans bc) (dq.trans bd)),
    d.trans da,ag,ac,cn.trans bc,dq.trans bd⟩

theorem Corner.unique (blue : Blue k) (ba : B.L A = k)
    (u : Red r) (v : Red s) (w : Red t) (p : Corner B A k r s) (q : Corner B A k r t) :
    s = t := by
  obtain ⟨_,e,h,g⟩ := ((labels B A).and ((p.windows u v).and (q.windows u w))).exists
  obtain ⟨_,a,m,n⟩ := (e.and (h.and g)).exists
  exact Window.unique blue (a.trans ba) (rr u) v w m n

theorem Corner.injective (blue : Blue k) (ba : B.L A = k)
    (u : Red r) (v : Red s) (w : Red t) (p : Corner B A k r s) (q : Corner B A k t s) :
    r = t := by
  obtain ⟨_,e,h,g⟩ := ((labels B A).and ((p.windows u v).and (q.windows w v))).exists
  obtain ⟨_,a,m,n⟩ := (e.and (h.and g)).exists
  have same := Window.injective blue (a.trans ba) v (rr u) (rr w) m n
  unfold Red at u w
  omega

end RACatalog.S0N2.RA79.EndColumn
