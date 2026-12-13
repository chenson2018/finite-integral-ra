/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutTests

/-! # Both possible directions of the third chain lead to contradictions -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe.Cut
open Filter Deletion
universe u
variable {X I : Type u} {M : code.Rep X} {V : Ultrafilter I}
  {x y m w v : I → X} {z : X} {b a d : ℕ}

theorem Diagram.falling (t : Diagram M V b (7 - b) d z x y m w v) : False := by
  obtain ⟨g,h,i,k,r,l,gz,hz,mz,_,_,gh,gi,hi,_,_,_,_⟩ := t.sample
  have u := t.blue
  have yw : ¬ Hit M V y w := fun e ↦ comparable M (rr t.red) (rev t.red hi.ym) l.sign
    (hi.yw.mpr e)
  have gw := step M u gz l.top (mt gi.yw.mp yw)
  have hw := step M u hz l.top (mt hi.yw.mp yw)
  have mv : Hit M V m v ∨ Hit M V y v := by
    by_contra! no
    have hv := step M u hw l.side (mt hi.yv.mp no.2)
    have vg := step M u l.low ((flip M (br u) gi.mm).trans (bd u))
      (fun e ↦ no.1 (gi.mv.mp (reverseRed M e)))
    exact tri u vg gh.my hv
  have xv : ¬ Hit M V x v := by
    intro e
    rcases mv with a|a
    · exact back t.nr t.mx t.xm a e
    exact back t.nr t.xy t.yx e a
  have xw : Hit M V x w := by
    by_contra n
    have hw' := step M u gh.xy gw (mt hi.xw.mp n)
    exact tri u (step M u hw' l.side (mt hi.xv.mp xv)) l.low hi.mx
  have mw := step M u mz l.top (fun e ↦ back t.nr t.mx t.xm (hi.mw.mp e) xw)
  have mv' := hi.mv.mp (diagonal M u mw l.side l.low ((flip M (br u) hi.mm).trans (bd u)))
  have gv := step M u gw l.side (fun e ↦ back t.nr t.ym t.my (gi.yv.mp e) mv')
  exact tri u (step M u gh.xy gv (mt hi.xv.mp xv)) l.low hi.mx


theorem Diagram.rising (t : Diagram M V b b d z x y m w v) : False := by
  obtain ⟨g,h,i,k,r,l,gz,hz,_,kz,rz,gh,gi,hi,hk,ik,ir,kr⟩ := t.sample
  have u := t.blue
  have hit {p : X} (lo : M.L (m i) p = b) (up : M.L p z = b) :
      Red (M.L (w i) p) ∨ Red (M.L (v i) p) := by
    by_contra! e
    exact tri u l.side (step M u l.low lo e.2)
      (step M u up l.top (mt (reverseRed M) e.1))
  have yk := (hit ik.my kz).imp ik.wy.mp ik.vy.mp
  have mr := (hit ir.mm rz).imp ir.wm.mp ir.vm.mp
  have wx : ¬ Hit M V w x := by
    intro wx
    have vy := yk.resolve_left (front t.nr t.xy t.yx wx)
    have vm := mr.resolve_left (fun e ↦ front t.nr t.mx t.xm e wx)
    exact front t.nr t.ym t.my vy vm
  have vx : ¬ Hit M V v x := by
    intro vx
    have wy := yk.resolve_right (front t.nr t.xy t.yx vx)
    have wm := mr.resolve_right (fun e ↦ front t.nr t.mx t.xm e vx)
    exact front t.nr t.ym t.my wy wm
  have yw : ¬ Hit M V y w := fun e ↦ comparable M (rr t.red) (rev t.red hi.ym) l.sign
    (hi.yw.mpr e)
  have hw := step M u hz l.top (mt hi.yw.mp yw)
  have kw := step M u hk.xy hw
    (fun e ↦ wx (ik.wx.mp (reverseRed M e)))
  have kv := step M u kw l.side (fun e ↦ vx (ik.vx.mp (reverseRed M e)))
  have vm : Hit M V v m := by
    by_contra n
    exact tri u (step M u l.low ir.mm (mt ir.vm.mp n)) kr.mx kv
  have wy := yk.resolve_right (fun e ↦ front t.nr t.ym t.my e vm)
  have xv : ¬ Hit M V x v := fun e ↦ fixed t.nr e vx t.xz
    (t.loop.mono fun _ p ↦ diagonal M u p.top p.side p.low p.up)
  have xw : ¬ Hit M V x w := fun e ↦ front t.nr wy yw e t.xy
  have gw := step M u gz l.top (mt gi.yw.mp yw)
  have hw' := step M u gh.xy gw (mt hi.xw.mp xw)
  exact tri u (step M u hw' l.side (mt hi.xv.mp xv)) l.low hi.mx

end RACatalog.S0N2.RA79.PageCover.Probe.Cut
