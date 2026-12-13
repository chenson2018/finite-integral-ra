/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BipartiteEnd
public import Solution.Theory.RA79.ReturnWall

/-!
# Colours at the middle of a return

Write h < w < l with h high and l low. If a high region is bipartite,
every high sample of the colour opposite to h must be above w in the
ordered test with the sample drawn first. The low version follows by
reversing blue. Neither claim assumes that either end is finite.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {a b : ℕ} {p x : X} {G H K L W : Probe M}

theorem boundedMiddle (k : Blue b) (lo : Far L (7 - b)) (wl : W.Joint L b) :
    ∃ p, col W p = 7 - b := by
  have : Nonempty X := ⟨W.val ∅⟩
  obtain ⟨F,test⟩ := uncovered M
  have rd := (eventually_all_finset F).mpr (fun x _ ↦ read W x)
  obtain ⟨i,e,h,r⟩ := (wl.and ((lo F).and rd)).exists
  obtain ⟨z,m,zw,zl⟩ := test (W.val i) (L.val i)
  have lz := (flip M (br k) ((h z m).resolve_left zl)).trans (bd k)
  exact ⟨z,(r z m).symm.trans (flip M k (step M k e lz (mt (reverseRed M) zw)))⟩

/-- A fixed upper bound on W suffices to control every high probe
with the same red sign as W at an ordinary point. -/
theorem aboveMiddle (k : Blue b) (bound : col W p = 7 - b) (g : Far G b)
    (r : Red a) (w : col W x = a) (h : col G x = a) : G.L W = 7 - b := by
  have ne : x ≠ p := by rintro rfl; exact rb r (br k) (w.symm.trans bound)
  obtain ⟨y,xy,py⟩ := bracket M r k ne
  obtain ⟨i,u,v,l⟩ := ((g {y}).and ((read G x).and (labels G W))).exists
  have xg := v.trans h
  have yg := (u y (by simp)).resolve_left (comparable M r xy xg)
  obtain ⟨j,q,s,t⟩ := ((read W p).and ((read W x).and l)).exists
  have wp := (flip M (br k) (q.trans bound)).trans (bd k)
  have wy := step M k wp py (comparable M r (s.trans w) xy)
  exact t.symm.trans (flip M k (step M k wy yg (comparable M r (s.trans w) xg)))

theorem targetAboveMiddle (k : Blue b) (bound : col W p = 7 - b) (g : Far G b)
    (r : Red a) (w : K.L W = a) (h : K.L G = a) : G.L W = 7 - b := by
  obtain ⟨_,v,z⟩ := ((colLabels K W).and (colLabels K G)).exists
  exact aboveMiddle k bound g r (v.trans w) (z.trans h)

theorem aboveHits (k : Blue b) (h : Far H b) (hw : H.Joint W b)
    (up : G.L W = 7 - b) : Red (G.L H) := by
  apply (values h G).resolve_right
  intro blue
  obtain ⟨_,s,t⟩ := ((labels G W).and (labels G H)).exists
  obtain ⟨_,u,v,z⟩ := (s.and (t.and hw)).exists
  exact tri k (v.trans blue) z ((flip M (br k) (u.trans up)).trans (bd k))

private theorem noAll (k : Blue b) (x : X) :
    ∃ K : Probe M, Far K b ∧ col K x = b := by
  obtain ⟨y,xy,_⟩ := extreme M (.inl rfl) k x ∅
  obtain ⟨K,g,d⟩ := UnsignedEnd.extremeProbe (M := M) k (.inr rfl) y
  refine ⟨K,g,(values g (atPoint M x)).resolve_left ?_⟩
  intro bad
  obtain ⟨i,e,r⟩ := ((read K y).and (read K x)).exists
  have yx : M.L y x = 2 := rev (.inl rfl) xy
  exact comparable M (.inr rfl) yx (e.trans d)
    (by rw [r]; exact bad)


/-- Even without a colouring, a bounded return middle lies below
some high probe in the comparison that samples the high probe first. -/
theorem someAboveMiddle (k : Blue b) (bound : col W p = 7 - b) :
    ∃ K : Probe M, Far K b ∧ K.L W = 7 - b := by
  obtain ⟨K,f,e⟩ := noAll (M := M) k p
  by_cases r : Red (K.L W)
  · obtain ⟨i,u⟩ := (colLabels K W).exists
    obtain ⟨G,g,a⟩ := UnsignedEnd.extremeProbe (M := M) k r (K.val i)
    exact ⟨G,g,aboveMiddle k bound g r u a⟩
  obtain ⟨x,y,z,xy,xz,yz⟩ := triple (atPoint M p) K W
  have zy := step M k ((flip M (br k) (xz.trans bound)).trans (bd k))
    (xy.trans e) (fun t ↦ r (yz ▸ reverseRed M t))
  exact ⟨K,f,yz.symm.trans (flip M k zy)⟩

namespace BipartiteEnd
variable {c : X → Bool} {d e : Bool}

private theorem mustAgree (k : Blue b) (t : Proper M b c) (h : Far H b)
    (hw : H.Joint W b) (bound : col W p = 7 - b) (u : Colour c H d)
    (g : Far G b) (v : Colour c G e) (below : G.L W = b) : d = e := by
  obtain ⟨K,f,w⟩ := someAboveMiddle k bound
  obtain ⟨l,z⟩ := chooseColour c K
  have ld := apart t f h z u (aboveHits k h hw w)
  have kg : Red (K.L G) := by
    apply (values g K).resolve_right
    intro eq
    obtain ⟨x,y,z,r,s,a⟩ := triple K G W
    exact tri k (r.trans eq) (a.trans below)
      ((flip M (br k) (s.trans w)).trans (bd k))
  have le := apart t f g z v kg
  cases d <;> cases e <;> cases l <;> simp_all

/-- A return reaching a fixed bound, including a mixed return,
lies below every high probe of the opposite colour. -/
theorem oppositeAbove (k : Blue b) (t : Proper M b c) (h : Far H b)
    (hw : H.Joint W b) (bound : col W p = 7 - b) (u : Colour c H d)
    (g : Far G b) (v : Colour c G e) (ne : d ≠ e) : G.L W = 7 - b := by
  have nr : ¬ Red (G.L W) := by
    intro r
    obtain ⟨F,j⟩ := t
    obtain ⟨i,hi,ci,w⟩ := ((g F).and (v.and (colLabels G W))).exists
    obtain ⟨K,f,a⟩ := UnsignedEnd.extremeProbe (M := M) k r (G.val i)
    have hit := aboveHits k h hw (aboveMiddle k bound f r w a)
    obtain ⟨l,z⟩ := chooseColour c K
    have ld := apart ⟨F,j⟩ f h z u hit
    obtain ⟨o,ho,co,s⟩ := ((f F).and (z.and (read K (G.val i)))).exists
    have bad := j _ _ hi ho (show Red (M.L (G.val i) (K.val o)) by rw [s,a]; exact r)
    rw [ci,co] at bad
    cases d <;> cases e <;> cases l <;> simp_all
  have below := mt (mustAgree k t h hw bound u g v) ne
  obtain ⟨i,q⟩ := (labels G W).exists
  obtain ⟨j,a,test,s⟩ := (q.and ((h {G.val i}).and hw)).exists
  have nz : G.L W ≠ 0 := by
    intro zero
    have same := (M.eq_zero_iff _ _).mp (a.trans zero)
    have m := test (G.val i) (by simp)
    rw [same,flip M k s] at m
    unfold Red at m
    unfold Blue at k
    omega
  have lt : M.L (G.val i) (W.val j) < 5 := M.lt _ _
  unfold Red at nr
  unfold Blue at k
  omega

end BipartiteEnd
end RACatalog.S0N2.RA79.EndColumn
