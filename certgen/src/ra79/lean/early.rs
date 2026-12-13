//! Successive crossings and return tests with retained targets.
use super::*;

pub(super) fn emit(name: &str, key: &str, data: Certificate) -> Result<Modules> {
    let (mut s, roots, hints) = inputs(name, key, data)?;
    if name == "mismatch" {
        s.extra += s.witnesses.len();
        s.witnesses.clear();
    }
    let mut a = Proof::new(&s, roots, hints);
    let (file, text) = match name {
        "incoming" => incoming(&mut a, &s),
        "turns" => turn(&mut a, &s, key),
        "hit" | "sign" => opposite(&mut a, &s, name),
        "mismatch" => mismatch(&mut a),
        "parallel_target" => parallel_target(&mut a, &s),
        "separated" => separated(&mut a, &s, key),
        "next_direct" => next(&mut a, &s, key == "1"),
        _ => unreachable!(),
    };
    Ok(vec![(file, a.finish(text)?)])
}

fn incoming(a: &mut Proof, s: &Sample) -> (String, String) {
    let text = header("A crossing into an unpaired probe", "ClauseRules")
        + "theorem incomingConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    (k : Blue b) (r : Red d) {p0 p1 p2 p4 : Ultrafilter X}
    (h0 : AtEnd M b p0) (h2 : AtEnd M (7 - b) p2)
    (c1 : Mixed M p0 p1 p4 b (3 - d))
    (u0 : first M p0 p2 = d) (u1 : first M p0 p1 = 7 - b)
    (noC : ∀ Q, AtEnd M b Q → first M Q p2 ≠ 7 - b → first M p2 Q ≠ b → False)
    (noD : ∀ Q, AtEnd M b Q → first M p2 Q = 3 - d → False)
    (noA : ∀ Q, AtEnd M (7 - b) Q → first M Q p0 = b) : False := by
  obtain ⟨p3,a3⟩ := (orderedJoint u0).arch k r h0 h2
  have a4 := c1.arch h0
  have h1 := c1.lo
";
    a.make(1);
    let e = edge(s.side.len());
    a.add("unitEq u0", &[e(0, 2, 1)]);
    a.add("unitEq u1", &[e(0, 1, -2)]);
    for (i, &b) in s.side.iter().enumerate() {
        if b == 2 {
            a.add(format!("noC p{i} h{i}"), &[e(i, 2, -2), e(2, i, 2)]);
            a.add(format!("noD p{i} h{i}"), &[-e(2, i, -1)]);
        } else if b == -2 {
            a.add(format!("unitEq (noA p{i} h{i})"), &[e(i, 0, 2)]);
        }
    }
    ("IncomingConflict".into(), text)
}

fn turn(a: &mut Proof, s: &Sample, case: &str) -> (String, String) {
    let (sign, hs, arch) = if case == "2" {
        (
            "d",
            "(noA : ∀ Q, AtEnd M b Q → first M p2 Q = 3 - d → first M Q p2 = d → False)
    (noC : ∀ Q, AtEnd M b Q → first M p1 Q ≠ b → first M Q p1 ≠ 7 - b → False)",
            "  obtain ⟨p4,a4⟩ := ((orderedJoint u1).revRed r).arch k (rr r) h0 h2\n",
        )
    } else {
        (
            "3 - d",
            "(noB : ∀ Q, AtEnd M (7 - b) Q → first M p0 Q ≠ 7 - b → first M Q p0 = d → False)",
            "  have j4 := (orderedJoint u1).revRed (rr r)
  rw [rd r] at j4
  obtain ⟨p4,a4⟩ := j4.arch k r h0 h2
",
        )
    };
    let text = header("Two successive one-way crossings", "ClauseRules")
        + &format!(
            "theorem turnConflict{case} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (k : Blue b) (r : Red d) {{p0 p1 p2 : Ultrafilter X}}
    (h0 : AtEnd M b p0) (h1 : AtEnd M (7 - b) p1) (h2 : AtEnd M (7 - b) p2)
    (u0 : first M p0 p1 = d) (u1 : first M p2 p0 = {sign})
    (u2 : first M p0 p2 = 7 - b) (u3 : first M p1 p0 = b)
    {hs} : False := by
  obtain ⟨p3,a3⟩ := (orderedJoint u0).arch k r h0 h1
{arch}"
        );
    let e = edge(s.side.len());
    a.make(0);
    for (k, &(i, j, d)) in s.facts.iter().enumerate() {
        a.add(format!("unitEq u{k}"), &[e(i, j, d)]);
    }
    for (i, &b) in s.side.iter().enumerate() {
        if case == "0" && b == -2 {
            a.add(format!("noB p{i} h{i}"), &[e(0, i, -2), -e(i, 0, 1)]);
        }
        if case == "2" && b == 2 {
            a.add(format!("noC p{i} h{i}"), &[e(1, i, 2), e(i, 1, -2)]);
            a.add(format!("noA p{i} h{i}"), &[-e(2, i, -1), -e(i, 2, 1)]);
        }
    }
    (format!("TurnConflict{case}"), text)
}

fn opposite(a: &mut Proof, s: &Sample, name: &str) -> (String, String) {
    let hit = name == "hit";
    let (size, file, premises) = if hit {
        (
            9,
            "HitConflict",
            "    (u1 : first M p0 p3 = 7 - b) (u2 : Red (first M p1 p0)) : False",
        )
    } else {
        (
            11,
            "SignConflict",
            "    (u1 : first M p0 p3 = d)
    (one : ∀ A B C D, Conditional M p1 A B (7 - b) d →
      Conditional M p1 C D (7 - b) (3 - d) → first M p1 A = b → first M p1 C = b → False) : False",
        )
    };
    let mut text = header("Opposite conditional companions", "Retained")
        + &format!(
            "theorem {name}Conflict {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (k : Blue b) (r : Red d) {{p0 p1 p2 p3 p4 : Ultrafilter X}}
    (h0 : AtEnd M b p0)
    (v1 : Conditional M p0 p1 p2 b d) (v3 : Conditional M p0 p3 p4 b (3 - d))
    (u0 : first M p0 p1 = 7 - b)
{premises} := by\n  classical\n  have c1 := v1.mixed
  have c3 := v3.mixed
  have h1 := c1.lo
  have h3 := c3.lo
  have a2 := c1.arch h0
  have a4 := c3.arch h0
"
        );
    for &(i, j, d) in &s.children[2..] {
        let w = j + 1;
        let r = red(d);
        text += &format!(
            "  obtain ⟨p{j},p{w},v{j}⟩ := conditional (M := M) p{i} (br k) {r}
  have c{j} := v{j}.mixed
  have a{w} := c{j}.backArch k {r} h{i}
  have h{j} := a{w}.hi\n"
        );
    }
    let e = edge(s.side.len());
    a.start(size);
    a.add("unitEq u0", &[e(0, 1, -2)]);
    a.add("unitEq u1", &[e(0, 3, if hit { -2 } else { 1 })]);
    let (u, v) = (size, size + 2);
    a.step(format!("obtain ⟨x,⟨p{u},p{},t{u}⟩,p{v},p{},t{v}⟩ := ((v1.retain F{size}).and (v3.retain F{size})).exists",u+1,v+1));
    a.step("let p15 : Ultrafilter X := pure x");
    a.copy(15, Some(0), 1, u, size, 1);
    a.copy(15, None, 3, v, size, -1);
    if hit {
        a.add("splitRed r u2", &[e(1, 0, 1), e(1, 0, -1)]);
        a.prefix(13);
        a.block(
            "have xy := (t9.oldP p1 m9_1).trans u0
obtain ⟨y,⟨p13,p14,t13⟩,g⟩ := ((v5.retain F13).and (firstPureLate xy)).exists
let p16 : Ultrafilter X := pure y
have jxy := orderedJoint g",
        );
        a.copy(16, Some(1), 5, 13, 13, 1);
        a.step("have w14 := t13.backWindow k");
        a.marks(14);
        a.joint(15, 16, -2, "jxy");
        a.witness(17, (15, 16, 1, 1), "jxy", "(br k)");
        a.witness(18, (15, 16, 1, -1), "jxy", "(br k)");
        a.witness(19, (1, 2, 1, -1), "(a2.wl.revBlue k)", "(br k)");
        a.witness(20, (1, 6, 1, -1), "(a6.wl.revBlue k)", "(br k)");
    } else {
        a.add("one p5 p6 p7 p8 v5 v7", &[-e(1, 5, 2), -e(1, 7, 2)]);
        a.step("have jx := orderedJoint ((t11.oldP p3 m11_3).trans u1)");
        a.witness(16, (15, 3, -1, 1), "jx", "");
        a.witness(17, (1, 2, 1, -1), "(a2.wl.revBlue k)", "(br k)");
        a.witness(18, (3, 10, 1, 1), "(a10.wl.revBlue k)", "(br k)");
        a.witness(19, (3, 10, 1, -1), "(a10.wl.revBlue k)", "(br k)");
    }
    for j in (size..15).step_by(2) {
        a.step(format!("have f{j} := h{j}.escapes {}", blue(s.side[j])));
    }
    (file.into(), text)
}

fn mismatch(a: &mut Proof) -> (String, String) {
    let text=header("An ordered comparison reversing a conditional sign","Retained")+"theorem mismatchConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    (k : Blue b) (r : Red d) {p0 p1 p2 : Ultrafilter X}
    (h0 : AtEnd M b p0) (v1 : Conditional M p0 p1 p2 b (3 - d))
    (u0 : first M p0 p1 = d) (u1 : first M p1 p0 = b) : False := by\n  classical\n  have c1 := v1.mixed
  have h1 := c1.lo
  have a2 := c1.arch h0
  obtain ⟨p3,p4,c3⟩ := mixed (M := M) p1 (br k) r
  obtain ⟨p5,p6,c5⟩ := mixed (M := M) p1 (br k) (rr r)
  have a4 := c3.backArch k r h1
  have a6 := c5.backArch k (rr r) h1
  have h3 := a4.hi
  have h5 := a6.hi
  obtain ⟨p7,p8,c7⟩ := mixed (M := M) p3 k r
  have h7 := c7.lo
  have a8 := c7.arch h3
";
    let e = edge(11);
    a.start(9);
    a.add("unitEq u0", &[e(0, 1, 1)]);
    a.add("unitEq u1", &[e(1, 0, 2)]);
    a.block(
        "have g : ∀ᶠ x in p1, ∀ T ∈ F9, first M (pure x) T = first M p1 T := by
  have m : ∀ᶠ x in p1, ∀ T ∈ F9.toFinset, first M (pure x) T = first M p1 T := by
    apply (eventually_all_finset _).mpr
    exact fun T _ ↦ (read M p1 T).mono fun _ e ↦ firstPureOfEventually e
  simpa only [List.mem_toFinset] using m
obtain ⟨x,t15,z⟩ := (g.and (read M p1 p0)).exists
let p15 : Ultrafilter X := pure x
have g15 := (firstPureOfEventually z).trans u1
obtain ⟨y,⟨p9,p10,t9⟩,xy⟩ := ((v1.retain F9).and (firstPureLate g15)).exists
let p16 : Ultrafilter X := pure y
have jxy := orderedJoint xy",
    );
    a.inherit(15, 1, 9, "t15");
    a.copy(16, Some(0), 1, 9, 9, -1);
    a.step("have f9 := h9.escapes (br k)");
    a.step("have w10 := t9.window k");
    a.marks(10);
    a.joint(15, 16, 2, "jxy");
    a.witness(11, (0, 2, -1, 1), "a2.hw", "k");
    a.witness(12, (6, 1, -1, 1), "a6.wl", "k");
    a.witness(13, (8, 7, -1, -1), "a8.wl", "k");
    a.witness(14, (15, 16, -1, -1), "jxy", "k");
    ("MismatchConflict".into(), text)
}

const ORDERED: &str = "OrderedRetained\npublic import Solution.Theory.RA79.CrossSeparation";
fn parallel_target(a: &mut Proof, s: &Sample) -> (String, String) {
    let text = header(
        "Parallel conditional companion and an ordered target",
        ORDERED,
    ) + "theorem BlueSides.parallelTarget {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p2 p3 V : Ultrafilter X} (k : Blue b) (r : Red d)
    (u : BlueSides M p0 p1 p2 b) (hq : first M p0 p1 = d)
    (v : Conditional M p0 p3 V b (3 - d))
    (hl : first M p0 p3 = d) (lh : first M p3 p0 = d) :
    first M p0 p2 = b ∧ first M p1 p2 = 7 - b := by
  classical
  by_contra denied
  have fail : first M p1 p2 = 7 - b → first M p0 p2 = b → False :=
    fun qw hw ↦ denied ⟨hw,qw⟩
  have h0 := u.hi
  have h1 := u.lo
  have h3 := v.mixed.lo
  have a2 : Arch M p0 p1 p2 b d := ⟨h0,h1,orderedJoint hq,u.hw,u.wl⟩
";
    let e = edge(s.side.len());
    a.make(0);
    a.steps.retain(|t| t != "have f14 := h14.escapes (br k)");
    for &(i, j, d) in &s.children {
        a.joint(i, j, d, &format!("c{j}.hl"));
    }
    a.add("unitEq hq", &[e(0, 1, 1)]);
    a.add("unitEq hl", &[e(0, 3, 1)]);
    a.add("unitEq lh", &[e(3, 0, 1)]);
    a.add("fail", &[-e(1, 2, -2), -e(0, 2, 2)]);
    a.prefix(14);
    a.block(
        "have g := genericRow M p2 F14
have hx := v.retain F14
obtain ⟨D,l0,l2,c⟩ := u.hw
rw [← l0] at hx
rw [← l2] at g
obtain ⟨⟨x,w⟩,⟨p14,_,t14⟩,tw,xw⟩ := ((pull hx).and ((pull g).and c)).exists
rw [l0] at t14
rw [l2] at tw
let p15 : Ultrafilter X := pure x
have h14 := t14.target
have f14 := h14.escapes (br k)
have jxw := orderedJoint ((firstPurePure M x w).trans xw)
have jxl := orderedJoint ((t14.oldP p3 m14_3).trans hl)",
    );
    a.add("unitEq t14.sign", &[e(15, 14, -1)]);
    a.inherit(14, 3, 14, "t14.oldU");
    a.inherit(15, 0, 14, "t14.oldP");
    a.witness(16, (15, 2, -1, -1), "jxw", "k");
    a.block(
        "have q16w (T : Ultrafilter X) (h : T ∈ F14) :
    code.cyc (3 - d) (first M p16 T) (first M p2 T) = true := by
  rw [← tw T h]
  exact (q16 T).2",
    );
    // The sampled point agrees with row 2 on the initial fourteen columns.
    for (d, t, u) in BAD {
        if d == -1 {
            for j in 0..14 {
                a.add(
                    format!("Rules.left {} (q16w p{j} m14_{j})", forbidden(d, t, u)),
                    &[-e(16, j, t), -e(2, j, u)],
                );
            }
        }
    }
    a.witness(17, (15, 3, -1, 1), "jxl", "");
    ("ParallelTarget".into(), text)
}

fn retained(a: &mut Proof, initial: usize, y: usize, w: usize) {
    let e = edge(a.sample.side.len());
    a.steps
        .retain(|t| t != &format!("have f{initial} := h{initial}.escapes k"));
    a.prefix(initial);
    if initial == 13 {
        a.block(
            "have g := genericRow M p2 F13
obtain ⟨_,y,w,_,⟨p13,_,t13⟩,tw,_,_,wy⟩ := u.path.sample
  (Eventually.of_forall fun _ ↦ trivial) (v7.retain F13) g
let p18 : Ultrafilter X := pure y
let p19 : Ultrafilter X := pure w
have h13 := t13.backTarget k
have f13 := h13.escapes k
have jwy := orderedJoint ((firstPurePure M w y).trans wy)",
        );
    } else {
        a.block(
            "have g : ∀ᶠ w in p2, ∀ T ∈ F24, first M (pure w) T = first M p2 T := by
  have m : ∀ᶠ w in p2, ∀ T ∈ F24.toFinset, first M (pure w) T = first M p2 T := by
    apply (eventually_all_finset _).mpr
    exact fun T _ ↦ (read M p2 T).mono fun _ e ↦ firstPureOfEventually e
  simpa only [List.mem_toFinset] using m
obtain ⟨_,y,w,_,⟨p24,_,t24⟩,tw,_,_,wy⟩ := u.path.sample
  (Eventually.of_forall fun _ ↦ trivial) (v7.retain F24) g
let p57 : Ultrafilter X := pure y
let p58 : Ultrafilter X := pure w
have h24 := t24.backTarget k
have f24 := h24.escapes k
have jwy := orderedJoint ((firstPurePure M w y).trans wy)",
        );
    }
    a.add(format!("unitEq t{initial}.sign"), &[e(y, initial, 1)]);
    a.inherit(initial, 7, initial, &format!("t{initial}.oldU"));
    a.inherit(y, 1, initial, &format!("t{initial}.oldP"));
    a.inherit(w, 2, initial, "tw");
    a.joint(w, y, 2, "jwy");
    let mut z = w + 1;
    for s in R {
        for t in R {
            a.witness(z, (y, w, s, t), "(jwy.revBlue k)", "(br k)");
            z += 1;
        }
    }
}

fn separated(a: &mut Proof, s: &Sample, key: &str) -> (String, String) {
    let hit = key == "1";
    let (title, name, cols, premises) = if hit {
        (
            "A hit at a failed return",
            "returnHit",
            "p0 p1 p2 p3 p4 p9",
            "
    (wh : first M p2 p0 = 3 - d) (wv : first M p2 p4 = d)
    (h9 : AtEnd M b p9) (gh : first M p9 p0 = d) :
    Red (first M p0 p9) := by
  apply (h9.colour p0).resolve_right
  intro hg
",
        )
    } else {
        (
            "Signs at a failed return",
            "returnSigns",
            "p0 p1 p2 p3 p4",
            " :
    first M p2 p0 = 3 - d ∧ first M p2 p4 = d := by
  classical
  by_contra denied
  have fail : first M p2 p0 = 3 - d → first M p2 p4 = d → False :=
    fun wh wv ↦ denied ⟨wh,wv⟩
",
        )
    };
    let text = header(title, ORDERED)
        + &format!(
            "theorem CompanionReturn.{name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{{cols} : Ultrafilter X}} (k : Blue b) (r : Red d)
    (u : CompanionReturn M p0 p1 p2 p3 p4 b d){premises}"
        )
        + "  have h0 := u.sides.hi
  have h1 := u.sides.lo
  have h3 := u.sep.lo
  have noSep (Q : Ultrafilter X) (f : Escapes Q) :
      first M p0 Q = b → first M p1 Q = 7 - b → False :=
    fun h l ↦ u.failure ⟨Q,h0,h1,f,h,l⟩
  have a2 : Arch M p0 p1 p2 b d :=
    ⟨h0,h1,orderedJoint u.forward,u.sides.hw,u.sides.wl⟩
  have c3 := (conditionalOfSeparator k (rr r) h3 u.hn u.sep.left u.sep.right).mixed
  have a4 := c3.arch h0
  obtain ⟨p5,p6,c5⟩ := mixed (M := M) p3 (br k) (rr r)
  have a6 := c5.backArch k (rr r) h3
  have h5 := a6.hi
  obtain ⟨p7,p8,v7⟩ := conditional (M := M) p1 (br k) r
  have c7 := v7.mixed
  have a8 := c7.backArch k r h1
  have h7 := a8.hi
";
    let e = edge(s.side.len());
    a.make(3);
    let mut facts = vec![
        (0, 1, 1, "u.forward"),
        (1, 0, -1, "u.backward"),
        (0, 2, -1, "u.mark"),
        (1, 2, -2, "u.other"),
        (0, 3, -1, "u.hn"),
        (1, 3, 1, "u.ln"),
        (3, 1, -1, "u.nl"),
        (0, 4, 2, "u.sep.left"),
        (3, 4, -2, "u.sep.right"),
        (3, 0, 1, "u.nh"),
    ];
    for i in 0..s.side.len() {
        a.add(format!("noSep p{i} f{i}"), &[-e(0, i, 2), -e(1, i, -2)]);
    }
    if hit {
        facts.extend([
            (2, 0, -1, "wh"),
            (2, 4, 1, "wv"),
            (9, 0, 1, "gh"),
            (0, 9, 2, "hg"),
        ]);
    } else {
        a.add("fail", &[-e(2, 0, -1), -e(2, 4, 1)]);
        retained(a, 13, 18, 19);
    }
    for (i, j, d, u) in facts {
        a.add(format!("unitEq {u}"), &[e(i, j, d)]);
    }
    (format!("ReturnConflict{key}"), text)
}

fn next(a: &mut Proof, s: &Sample, is_blue: bool) -> (String, String) {
    let (name, file, lj, cmp, p) = if is_blue {
        ("nextBlue", "NextBlue", "_lj", "=", 63)
    } else {
        ("nextOther", "NextOther", "_lj", "≠", 2)
    };
    let text = header(
        "Separation at the next companion",
        "Retained\npublic import Solution.Theory.RA79.CrossSeparation",
    ) + &format!(
        "theorem {name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    (k : Blue b) (r : Red d) {{p0 p1 p2 p3 p4 p5 p6 p7 p8 : Ultrafilter X}}
    (u : FailedReturn M p0 p1 p2 b d)
    (v3 : Conditional M p0 p3 p4 b (3 - d))
    (lw : first M p1 p2 = 7 - b) (ln : first M p1 p3 = d)
    (nl : first M p3 p1 = 3 - d) (hn : first M p0 p3 = 3 - d)
    (failure : ¬ ∃ S, Separates M p0 p3 S b)
    (v5 : Conditional M p3 p5 p6 (7 - b) (3 - d))
    (v7 : Conditional M p1 p7 p8 (7 - b) d)
    (jt : first M p5 p6 = b) (nt : first M p3 p6 = 7 - b)
    (jl : first M p5 p1 = 7 - b) ({lj} : first M p1 p5 = b)
    (np : ¬ (first M p7 p1 = 3 - d ∧ first M p1 p7 = 3 - d))
    (nj : ¬ (first M p3 p0 = d ∧ first M p3 p5 = d ∧ first M p5 p3 = d))
    (branch : first M p0 p5 {cmp} b) : False := by
  classical
  have h0 := u.sides.hi
  have h1 := u.sides.lo
  have a2 : Arch M p0 p1 p2 b d :=
    ⟨h0,h1,orderedJoint u.forward,u.sides.hw,u.sides.wl⟩
  have c3 := v3.mixed
  have a4 := c3.arch h0
  have h3 := c3.lo
  have c5 := v5.mixed
  have a6 := c5.backArch k (rr r) h3
  have h5 := a6.hi
  have c7 := v7.mixed
  have a8 := c7.backArch k r h1
  have h7 := a8.hi
  have no1 (Q : Ultrafilter X) (f : Escapes Q) :
      first M p0 Q = b → first M p1 Q = 7 - b → False :=
    fun h l ↦ u.failure ⟨Q,h0,h1,f,h,l⟩
  have no3 (Q : Ultrafilter X) (f : Escapes Q) :
      first M p0 Q = b → first M p3 Q = 7 - b → False :=
    fun h l ↦ failure ⟨Q,h0,h3,f,h,l⟩
  have noP : first M p7 p1 = 3 - d → first M p1 p7 = 3 - d → False :=
    fun x y ↦ np ⟨x,y⟩
  have noJ : first M p3 p0 = d → first M p3 p5 = d → first M p5 p3 = d → False :=
    fun x y z ↦ nj ⟨x,y,z⟩
"
    );
    let e = edge(s.side.len());
    if is_blue {
        a.rows = 64;
        a.witness(63, (0, 5, 1, -1), "(orderedJoint branch)", "k");
        a.add("unitEq branch", &[e(0, 5, 2)]);
    } else {
        a.add("branch", &[-e(0, 5, 2)]);
    }
    a.step(format!("obtain ⟨p9,_,c9⟩ := mixed (M := M) p{p} k (rr r)"));
    a.step("have h9 := c9.lo");
    a.joint(p, 9, -1, "c9.hl");
    for w in [2, 4, 6, 8] {
        a.add(format!("childUp w{w} c9"), &[-e(p, w, -1), e(9, w, 2)]);
    }
    a.make(3);
    retained(a, 24, 57, 58);
    for i in 0..s.side.len() {
        for l in [1, 3] {
            a.add(format!("no{l} p{i} f{i}"), &[-e(0, i, 2), -e(l, i, -2)]);
        }
    }
    a.add("noP", &[-e(7, 1, -1), -e(1, 7, -1)]);
    a.add("noJ", &[-e(3, 0, 1), -e(3, 5, 1), -e(5, 3, 1)]);
    for (i, j, d, t) in [
        (0, 1, 1, "u.forward"),
        (1, 0, -1, "u.backward"),
        (0, 2, -1, "u.mark"),
        (1, 2, -2, "lw"),
        (0, 3, -1, "hn"),
        (1, 3, 1, "ln"),
        (3, 1, -1, "nl"),
        (5, 6, 2, "jt"),
        (3, 6, -2, "nt"),
        (5, 1, -2, "jl"),
        (1, 5, 2, lj),
    ] {
        a.add(format!("unitEq {t}"), &[e(i, j, d)]);
    }
    (file.into(), text)
}
