//! Partner tests and transfer of separation across a failed return.
use super::*;

type Witness = (usize, usize, i32, i32);

pub(super) fn emit(name: &str, key: &str, data: Certificate) -> Result<Modules> {
    let (mut sample, roots, hints) = inputs(name, key, data)?;
    // Late samples may be needed by witnesses. Postpone those requests
    // until their parameters have been introduced in the Lean context.
    let late = if matches!(name, "paired" | "unpaired_path" | "transfer") {
        sample.extra += sample.witnesses.len();
        std::mem::take(&mut sample.witnesses)
    } else {
        vec![]
    };
    if name == "transfer" {
        // Given companions appear before the ones introduced by make().
        sample
            .children
            .sort_by_key(|&(i, _, d)| !matches!((i, d), (0, -1) | (3, -1)));
    }
    let mut a = Proof::new(&sample, roots, hints);
    if matches!(name, "paired" | "unpaired_sign" | "partner_sign") {
        for &(i, j, d) in &sample.children[2..] {
            let b = sample.side[i];
            let w = j + 1;
            a.step(format!(
                "obtain ⟨p{j},p{w},v{j}⟩ := conditional (M := M) p{i} {} {}",
                blue(b),
                red(d)
            ));
            a.step(format!("have c{j} := v{j}.mixed"));
            if b == 2 {
                a.step(format!("have a{w} := c{j}.arch h{i}"));
                a.step(format!("have h{j} := c{j}.lo"));
            } else {
                a.step(format!("have a{w} := c{j}.backArch k {} h{i}", red(d)));
                a.step(format!("have h{j} := a{w}.hi"));
            }
        }
    }
    let (file, title, theorem) = match name {
        "unpaired_sign" => {
            single(&mut a, &sample);
            (
                "SingleSignConflict".into(),
                "Two outgoing signs at an unpaired probe",
                SINGLE.into(),
            )
        }
        "partner_sign" => (
            format!("PartnerConflict{key}"),
            "Comparisons with the partner of a target",
            partner(&mut a, &sample, key),
        ),
        "paired" => {
            paired(&mut a, &late);
            (
                "PairedConflict".into(),
                "The last case of an unpaired source",
                PAIRED.into(),
            )
        }
        "unpaired_path" => {
            let (file, theorem) = path(&mut a, &sample, &late, key.parse()?);
            (file, "A path with two unpaired middle probes", theorem)
        }
        "transfer" => {
            let (file, text) = transfer(&mut a, &sample, &late, key)?;
            return Ok(vec![(file, a.finish(text)?)]);
        }
        _ => anyhow::bail!("unknown partner test {name}"),
    };
    let text = header(title, "PartnerRules") + &theorem;
    Ok(vec![(file, a.finish(text)?)])
}

fn units(a: &mut Proof, units: &[(&str, usize, usize, i32)]) {
    let e = edge(a.sample.side.len());
    for &(name, i, j, d) in units {
        a.add(format!("unitEq {name}"), &[e(i, j, d)]);
    }
}

fn no_partner(a: &mut Proof, sample: &Sample, signs: bool) {
    let e = edge(sample.side.len());
    for (j, &s) in sample.side.iter().enumerate() {
        if s != -2 {
            continue;
        }
        a.add(
            format!("rejectPartners h0 n0 h{j}"),
            &[e(0, j, -2), e(j, 0, 2)],
        );
        if signs {
            a.add(
                format!("rejectNegative r (s0 p{j} h{j}).1"),
                &[-e(0, j, -1)],
            );
            a.add(
                format!("rejectNegative r (s0 p{j} h{j}).2"),
                &[-e(j, 0, -1)],
            );
        }
    }
}

const SINGLE: &str = "theorem singleSignConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p3 : Ultrafilter X} (k : Blue b) (r : Red d)
    (h0 : AtEnd M b p0) (n0 : ¬ HasPartner M b p0)
    (h1 : AtEnd M (7 - b) p1) (h3 : AtEnd M (7 - b) p3)
    (u1 : first M p0 p1 = d) (u3 : first M p0 p3 = 3 - d) : False := by
  classical
  obtain ⟨p2,v1⟩ := conditionalOfFirst k r h1 u1
  obtain ⟨p4,v3⟩ := conditionalOfFirst k (rr r) h3 u3
  have c1 := v1.mixed
  have c3 := v3.mixed
  have a2 := c1.arch h0
  have a4 := c3.arch h0
";

fn single(a: &mut Proof, sample: &Sample) {
    a.start(19);
    units(a, &[("u1", 0, 1, 1), ("u3", 0, 3, -1)]);
    let (x, y, z) = (a.rows - 3, a.rows - 2, a.rows - 1);
    a.block(&format!(
        "obtain ⟨x,tx⟩ := (genericRow M p0 F19).exists
let p{x} : Ultrafilter X := pure x
have xl := (tx p1 m19_1).trans u1
have xn := (tx p3 m19_3).trans u3
obtain ⟨y,⟨p19,p20,t19⟩,xy⟩ := ((v7.retain F19).and (firstPureLate xl)).exists
let p{y} : Ultrafilter X := pure y
have jxy := orderedJoint xy"
    ));
    a.inherit(x, 0, 19, "tx");
    a.copy(y, Some(1), 7, 19, 19, -1);
    a.prefix(21);
    a.block(&format!(
        "obtain ⟨z,⟨p21,p22,t21⟩,⟨p23,p24,t23⟩,xz⟩ :=
  ((v9.retain F21).and ((v11.retain F21).and (firstPureLate xn))).exists
let p{z} : Ultrafilter X := pure z
have jxz := orderedJoint xz"
    ));
    a.copy(z, Some(3), 9, 21, 21, 1);
    a.copy(z, None, 11, 23, 21, -1);
    a.joint(x, y, 1, "jxy");
    a.joint(x, z, -1, "jxz");
    for j in [19, 21, 23] {
        a.step(format!("have f{j} := h{j}.escapes k"));
    }
    no_partner(a, sample, false);
}

// The two witness legs are active only when every guard literal is false.
fn guarded_legs(a: &mut Proof, z: usize, (i, j, u, v): Witness, guard: &[i32], proof: &str) {
    let n = a.sample.side.len();
    let e = edge(n);
    let mut vars = vec![];
    for (idx, &lit) in guard.iter().enumerate() {
        let (p, q, d) = a.decode(lit);
        let label = if d == 1 { "d" } else { "3 - d" };
        vars.push(format!("(g{idx} : first M p{p} p{q} ≠ {label})"));
    }
    let vars = vars.join(" ");
    for (x, sign, part) in [(i, u, 1), (j, v, 2)] {
        for (r, s, t) in BAD {
            if r != sign {
                continue;
            }
            for k in 0..n {
                let mut term = format!("leftRev {} ({proof} p{k}).{part}", forbidden(r, s, t));
                if !guard.is_empty() {
                    term = format!("(fun {vars} ↦ {term})");
                }
                let mut clause = guard.to_vec();
                clause.extend([-e(x, k, t), -e(z, k, s)]);
                a.add(term, &clause);
            }
        }
    }
}

fn partner(a: &mut Proof, sample: &Sample, case: &str) -> String {
    let n = sample.side.len();
    let e = edge(n);
    let (d, pl, lp) = if case == "0" {
        (1, "d", "3 - d")
    } else {
        (-1, "3 - d", "d")
    };
    let ext = match case {
        "1" => "\n    (ph : first M p5 p0 = b)",
        "2" => "\n    (hp : first M p0 p5 = 3 - d)",
        _ => "",
    };
    let sign = red(d);
    let theorem = format!(
        "theorem partnerConflict{case} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{p0 p1 p3 p4 p5 p6 : Ultrafilter X}} (k : Blue b) (r : Red d)
    (u : PartnerInstance M p0 p1 p3 p4 p5 p6 b d)
    (pl : first M p5 p1 = {pl}) (lp : first M p1 p5 = {lp}){ext} : False := by
  classical
  have n0 := u.alone
  have s0 := u.signs
  have h0 := u.way.hi
  have h1 := u.way.lo
  have h5 := u.sep.hi
  obtain ⟨p2,v1⟩ := conditionalOfFirst k r h1 u.way.forward
  have v3 := u.companion
  have c1 := v1.mixed
  have c3 := v3.mixed
  have h3 := c3.lo
  have a2 := c1.arch h0
  have a4 := c3.arch h0
  have a6 := (conditionalOfSeparator k {sign} h1 pl u.sep.left u.sep.right).mixed.arch h5
"
    );
    let samples: &[usize] = if case == "2" { &[1, 3] } else { &[3] };
    let early = n - 2 * samples.len();
    a.start(early);
    units(
        a,
        &[
            ("u.way.forward", 0, 1, 1),
            ("u.miss", 0, 3, -2),
            ("u.sep.left", 5, 6, 2),
            ("u.sep.right", 1, 6, -2),
            ("pl", 5, 1, d),
            ("lp", 1, 5, -d),
        ],
    );
    if case == "1" {
        units(a, &[("ph", 5, 0, 2)]);
    }
    if case == "2" {
        units(a, &[("hp", 0, 5, -1)]);
    }
    let z = a.rows - 1;
    let x = z - samples.len();
    a.block(&format!(
        "obtain ⟨x,p{early},p{},t{early}⟩ := (v3.retain F{early}).exists
let p{x} : Ultrafilter X := pure x
have xn := (t{early}.oldP p3 m{early}_3).trans u.miss",
        early + 1
    ));
    a.copy(x, Some(0), 3, early, early, -1);
    a.step(format!("have f{early} := h{early}.escapes (br k)"));
    if case == "2" {
        a.prefix(13);
        a.block(&format!(
            "have xl := (t11.oldP p1 m11_1).trans u.way.forward
obtain ⟨y,⟨p13,p14,t13⟩,xy⟩ := ((v7.retain F13).and (firstPureLate xl)).exists
let p{} : Ultrafilter X := pure y",
            x + 1
        ));
        a.copy(x + 1, Some(1), 7, 13, 13, -1);
        a.step("have f13 := h13.escapes k");
        a.joint(14, 13, -2, "t13.side");
    }
    a.prefix(n);
    a.block(&format!(
        "obtain ⟨z,tz,xz⟩ := ((genericRow M p3 F{n}).and (firstPureLate xn)).exists
let p{z} : Ultrafilter X := pure z
have jxz := orderedJoint xz"
    ));
    a.inherit(z, 3, n, "tz");
    for &i in samples {
        let (other, lab, eq) = if i == 1 {
            (x + 1, "xy", "u.way.forward")
        } else {
            (z, "xz", "u.miss")
        };
        a.block(&format!(
            "have conj{i} (T : Ultrafilter X) :
    code.cyc (first M p0 p{i}) (first M p{other} T) (first M p{x} T) = true := by
  rw [{eq}]
  exact (orderedJoint {lab}).after T"
        ));
        for (u, v, w) in BAD {
            for j in 0..n {
                a.add(
                    format!("Rules.forbid {} (conj{i} p{j})", forbidden(u, v, w)),
                    &[-e(0, i, u), -e(other, j, v), -e(x, j, w)],
                );
            }
        }
    }
    let j = n + sample.witnesses.len();
    a.step(format!(
        "obtain ⟨p{j},q{j}⟩ := jxz.redWitnessRow (br k) (rr r) r"
    ));
    guarded_legs(a, j, (x, z, -1, 1), &[e(0, 3, -1)], &format!("q{j}"));
    if case == "1" {
        let j = j + 1;
        a.step(format!(
            "obtain ⟨p{j},q{j}⟩ := jxz.blueRedWitness (br k) (rr r)"
        ));
        guarded_legs(a, j, (x, z, -2, -1), &[], &format!("q{j}"));
    }
    no_partner(a, sample, true);
    theorem
}

const PAIRED: &str = "theorem pairedConflict {X : Type*} {M : code.Rep X} {b d : ℕ}
    {p0 p1 p5 p6 p2 p4 : Ultrafilter X} (k : Blue b) (r : Red d)
    (o : OneWay M p0 p1 b d) (v5 : Conditional M p0 p5 p6 b (3 - d))
    (miss : first M p0 p5 = 7 - b) (s : Separates M p2 p1 p4 b)
    (pl : first M p2 p1 = 3 - d) (ph : first M p2 p0 = d)
    (hp : first M p0 p2 = b) : False := by
  classical
  have h0 := o.hi
  have h1 := o.lo
  have h2 := s.hi
  obtain ⟨p3,v1,retain⟩ := orderedRetained k r h1 o.forward
  have c1 := v1.mixed
  have c5 := v5.mixed
  have h5 := c5.lo
  have a3 := c1.arch h0
  have a4 := (conditionalOfSeparator k (rr r) h1 pl s.left s.right).mixed.arch h2
  have a6 := c5.arch h0
";

fn witnesses(a: &mut Proof, requests: &[Witness], paired: bool) {
    for (z, &(i, j, u, v)) in (a.sample.side.len()..).zip(requests) {
        let (joint, colour) = if paired && i == a.rows - 2 {
            ("(orderedJoint t11.mark)".to_owned(), "k")
        } else if paired && i == a.rows - 1 {
            ("(orderedJoint t14.mark)".to_owned(), "(br k)")
        } else if let Some(name) = a.legs.get(&(i, j)) {
            (name.clone(), "k")
        } else {
            (format!("({}.revBlue k)", a.legs[&(j, i)]), "(br k)")
        };
        a.witness(z, (i, j, u, v), &joint, colour);
    }
}

fn paired(a: &mut Proof, requests: &[Witness]) {
    let (x, y) = (a.rows - 2, a.rows - 1);
    a.start(11);
    units(
        a,
        &[
            ("o.forward", 0, 1, 1),
            ("o.backward", 1, 0, 2),
            ("miss", 0, 5, -2),
            ("s.left", 2, 4, 2),
            ("s.right", 1, 4, -2),
            ("hp", 0, 2, 2),
            ("ph", 2, 0, 1),
            ("pl", 2, 1, -1),
        ],
    );
    a.block(&format!(
        "obtain ⟨x,⟨p11,t11⟩,p12,p13,t12⟩ := ((retain F11).and (v5.retain F11)).exists
let p{x} : Ultrafilter X := pure x
have f11 := t11.free
have w11 := t11.window k"
    ));
    a.inherit(11, 3, 11, "t11.oldV");
    units(a, &[("t11.sign", x, 1, 1), ("t11.mark", x, 11, 2)]);
    a.joint(11, 1, 2, "t11.side");
    a.copy(x, Some(0), 5, 12, 11, -1);
    a.block(
        "have f12 := h12.escapes (br k)
have w13 := t12.window k",
    );
    a.prefix(14);
    a.block(&format!(
        "obtain ⟨y,p14,p15,t14⟩ := (v9.retain F14).exists
let p{y} : Ultrafilter X := pure y"
    ));
    a.copy(y, Some(5), 9, 14, 14, -1);
    a.block(
        "have f14 := h14.escapes k
have w15 := t14.backWindow k",
    );
    a.joint(15, 14, -2, "t14.side");
    for w in [11, 13, 15] {
        a.marks(w);
    }
    witnesses(a, requests, true);
}

fn path(a: &mut Proof, sample: &Sample, requests: &[Witness], sign: i32) -> (String, String) {
    let n = sample.side.len();
    let e = edge(n);
    let (name, last, extra, given) = if sign == 1 {
        ("Positive", "d", "", "")
    } else {
        (
            "Negative",
            "3 - d",
            "
    (v11 : Conditional M p0 p11 p12 b (3 - d)) (miss : first M p0 p11 = 7 - b)",
            " p11 p12",
        )
    };
    let reverse = red(sign);
    let mut theorem = format!(
        "theorem unpairedPath{name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{p2 p0 p1 p4{given} p3 p5 p8 p10 : Ultrafilter X}} (k : Blue b) (r : Red d)
    (u : OneWay M p2 p0 (7 - b) d) (o : OneWay M p0 p1 b d)
    (v : OneWay M p1 p4 (7 - b) d)
    (n0 : ¬ HasPartner M b p0) (n1 : ¬ HasPartner M (7 - b) p1)
    (s0 : IncidentSign M b p0 d) (s1 : IncidentSign M (7 - b) p1 d){extra}
    (s : Separates M p3 p2 p8 b) (t : Separates M p4 p5 p10 b)
    (_ak : first M p2 p3 = 3 - d) (ka : first M p3 p2 = d)
    (qp : first M p5 p4 = {last}) : False := by
  classical
  have h0 := o.hi
  have h1 := o.lo
  have h2 := u.hi
  have h3 := s.hi
  have h4 := t.hi
  have h5 := t.lo
  obtain ⟨p6,a6⟩ := (orderedJoint o.forward).arch k r h0 h1
  obtain ⟨p7,a7⟩ := ((orderedJoint u.forward).revRed r).arch k (rr r) h0 h2
  have a8 := (conditionalOfSeparator k r h2 ka s.left s.right).mixed.arch h3
  obtain ⟨p9,a9⟩ := ((orderedJoint v.forward).revRed r).arch k (rr r) h4 h1
  have reverse := (orderedJoint qp).revRed {reverse}
"
    );
    if sign == -1 {
        theorem += "  rw [rd r] at reverse
  have c11 := v11.mixed
  have h11 := c11.lo
  have a12 := c11.arch h0
";
        units(a, &[("miss", 0, 11, -2)]);
    }
    let label = label(-sign);
    theorem += &format!(
        "  have a10 : Arch M p4 p5 p10 b {label} :=
    ⟨h4,h5,reverse,orderedJoint t.left,by
      have j := (orderedJoint t.right).revBlue (br k)
      rwa [bd k] at j⟩
  have avoid (P : Ultrafilter X) (h : AtEnd M b P) :
      first M p1 P ≠ b → first M P p1 ≠ 7 - b → False := by
    have g := rejectPartners h1 n1 (L := P) (by rwa [bd k])
    rwa [bd k] at g
  have avoidSep (P : Ultrafilter X) (h : AtEnd M b P) (W : Ultrafilter X) :
      first M p1 W = 7 - b → first M P W = b → False := by
    have g := rejectSeparator (br k) h1 n1 (L := P) (by rwa [bd k]) W
    rwa [bd k] at g
  have pos (P : Ultrafilter X) (h : AtEnd M b P) := s1 P (by rwa [bd k])
"
    );
    a.make(usize::from(sign == -1));
    units(
        a,
        &[
            ("o.forward", 0, 1, 1),
            ("o.backward", 1, 0, 2),
            ("u.forward", 2, 0, 1),
            ("u.backward", 0, 2, -2),
            ("ka", 3, 2, 1),
            ("_ak", 2, 3, -1),
            ("s.left", 3, 8, 2),
            ("s.right", 2, 8, -2),
            ("v.forward", 1, 4, 1),
            ("v.backward", 4, 1, -2),
            ("t.left", 4, 10, 2),
            ("t.right", 5, 10, -2),
            ("qp", 5, 4, sign),
        ],
    );
    no_partner(a, sample, true);
    for (j, &s) in sample.side.iter().enumerate() {
        if s == 2 {
            a.add(format!("avoid p{j} h{j}"), &[e(1, j, 2), e(j, 1, -2)]);
            a.add(
                format!("rejectNegative r (pos p{j} h{j}).1"),
                &[-e(1, j, -1)],
            );
            a.add(
                format!("rejectNegative r (pos p{j} h{j}).2"),
                &[-e(j, 1, -1)],
            );
            for w in 0..n {
                a.add(
                    format!("avoidSep p{j} h{j} p{w}"),
                    &[-e(1, w, -2), -e(j, w, 2)],
                );
            }
        } else if s == -2 {
            for w in 0..n {
                a.add(
                    format!("rejectSeparator k h0 n0 h{j} p{w}"),
                    &[-e(0, w, 2), -e(j, w, -2)],
                );
            }
        }
    }
    witnesses(a, requests, false);
    if sign == -1 {
        let mut z = n + requests.len();
        for u in R {
            for v in R {
                let rule = if u == v {
                    "sameWitness"
                } else {
                    "oppositeWitness"
                };
                a.step(format!("obtain ⟨p{z},q{z}⟩ := {rule} k {} p0 h3", red(u)));
                if u == -1 {
                    a.step(format!("rw [rd r] at q{z}"));
                }
                let guard = if u == v {
                    vec![e(0, 3, 1), e(0, 3, -1)]
                } else {
                    vec![e(0, 3, u)]
                };
                let args = if u != v {
                    "g0"
                } else if u == 1 {
                    "g0 g1"
                } else {
                    "g1 g0"
                };
                guarded_legs(a, z, (0, 3, u, v), &guard, &format!("q{z} {args}"));
                z += 1;
            }
        }
    }
    (format!("UnpairedPath{name}"), theorem)
}

fn transfer(
    a: &mut Proof,
    sample: &Sample,
    requests: &[Witness],
    mode: &str,
) -> Result<(String, String)> {
    let (name, title, j, need): (_, _, Option<usize>, &[usize]) = match mode {
        "marks" => ("Marks", "Return marks at the companion", None, &[0, 1, 2]),
        "table" => (
            "Table",
            "Transfer table when the first probe misses its companion",
            Some(7),
            &[1, 2, 4, 5, 6, 8, 9],
        ),
        "transfer" => (
            "Step",
            "Transfer of separation to a companion",
            Some(9),
            &[2, 3, 4, 5],
        ),
        _ => anyhow::bail!("unknown transfer test {mode}"),
    };
    let n = sample.side.len();
    let e = edge(n);
    a.make(if j.is_some() { 2 } else { 1 });
    for &(i, j, d) in &sample.children {
        a.joint(i, j, d, &format!("c{j}.hl"));
    }
    for (z, &(i, w, r, s)) in (n..).zip(requests) {
        let leg = if sample.side[i] == 2 {
            format!("a{w}.hw")
        } else {
            format!("(a{w}.wl.revBlue k)")
        };
        a.witness(z, (i, w, r, s), &leg, blue(sample.side[i]));
    }
    let mut text = header(
        title,
        "ClauseRules\npublic import Solution.Theory.RA79.CrossSeparation",
    );
    let params = j.map(|i| format!(" p{i} p{}", i + 1)).unwrap_or_default();
    write!(
        text,
        "theorem transfer{name} {{X : Type*}} {{M : code.Rep X}} {{b d : ℕ}}
    {{p0 p1 p2 p3 p4{params} : Ultrafilter X}} (k : Blue b) (r : Red d)
    (u : FailedReturn M p0 p1 p2 b d) (v3 : Conditional M p0 p3 p4 b (3 - d))"
    )?;
    if mode == "table" {
        text += "\n    (miss : first M p0 p3 = 7 - b)";
        units(a, &[("miss", 0, 3, -2)]);
    }
    if mode == "transfer" {
        text += "\n    (failure : ¬ ∃ S, Separates M p0 p3 S b)";
    }
    if let Some(j) = j {
        write!(
            text,
            "\n    (v{j} : Conditional M p3 p{j} p{} (7 - b) (3 - d))",
            j + 1
        )?;
    }

    // The SAT instance negates a stronger conjunction. Only the fields of
    // SeparationTests need to be included in the final Lean statement.
    let clause = constraints::transfer_goal(mode, sample.side.len());
    let goals: Vec<_> = clause
        .iter()
        .map(|&lit| {
            let (i, t, d) = a.decode(lit);
            let value = label(d).trim_matches(['(', ')']);
            format!("first M p{i} p{t} = {value}")
        })
        .collect();
    text += " :\n    ";
    text += &need
        .iter()
        .map(|&i| goals[i].as_str())
        .collect::<Vec<_>>()
        .join(" ∧\n    ");
    text += " := by
  by_contra denial
  have h0 := u.sides.hi
  have h1 := u.sides.lo
  have a2 : Arch M p0 p1 p2 b d := ⟨h0,h1,orderedJoint u.forward,u.sides.hw,u.sides.wl⟩
  have c3 := v3.mixed
  have h3 := c3.lo
  have a4 := c3.arch h0
";
    if let Some(j) = j {
        let w = j + 1;
        write!(
            text,
            "  have c{j} := v{j}.mixed
  have a{w} := c{j}.backArch k (rr r) h3
  have h{j} := a{w}.hi
"
        )?;
    }
    if mode == "table" {
        text += "  -- The auxiliary high probe can be chosen arbitrarily.
  let p9 := p0
  have h9 : AtEnd M b p9 := h0
";
    }
    let (l, failure) = if mode == "transfer" {
        (3, "failure")
    } else {
        (1, "u.failure")
    };
    write!(
        text,
        "  have noSep (P : Ultrafilter X) (f : Escapes P) (left : first M p0 P = b)
      (right : first M p{l} P = 7 - b) : False := {failure} ⟨P,h0,h{l},f,left,right⟩
  have excluded"
    )?;
    for (i, goal) in goals.iter().enumerate() {
        let var = if need.contains(&i) { "g" } else { "_g" };
        write!(text, "\n      ({var}{i} : {goal})")?;
    }
    text += " : False :=\n    denial ⟨";
    text += &need
        .iter()
        .map(|i| format!("g{i}"))
        .collect::<Vec<_>>()
        .join(",");
    text += "⟩\n";
    a.add("excluded", &clause);
    for w in 0..n {
        a.add(format!("noSep p{w} f{w}"), &[-e(0, w, 2), -e(l, w, -2)]);
    }
    units(
        a,
        &[
            ("u.forward", 0, 1, 1),
            ("u.backward", 1, 0, -1),
            ("u.mark", 0, 2, -1),
        ],
    );
    Ok((format!("Transfer{name}"), text))
}
