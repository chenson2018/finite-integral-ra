// The extension used for the mixed witness of 1042. Classes X, Y, Z are 0, 1, 2.
// The first five points stand for old profiles x, X minus x, T, Y minus T, Z.
// No edges are specified among them. The distinguished new point w receives x,
// sends to T, and has no other incident edges to old points.
//
// Each row describes a group. A single letter gives one point, a repeated
// letter gives two points, and three letters give five repetitions of those
// classes around Z/15. In a row, X, Y or Z sends to that class in the
// destination group from every other class of this group. A pair of stars
// gives a directed four-cycle between two groups of size two.
//
// The first six new groups prepare the two extra points behaving like x.
// The middle groups introduce w and supply common predecessors. The final
// groups add two-step paths between points of the same class which still
// lack them. Groups and vertices redundant in this combined table have
// already been deleted.
const W_GROUP: usize = 63;

#[rustfmt::skip]
const GROUPS: &[(&str, &str)] = &[
    ("X",   ".------ZZ--YYYY----YY-----------------------------------------YZ---Y---Y------"),
    ("X",   "-.-----ZZ--YYYY----YY-----------------------------------------Y----Y---Y------"),
    ("Y",   "--.--XXZZ-----------------XXXXXX--------------------------------XXX-X--------X"),
    ("Y",   "---.-XXZZ-----------------XXXXXX--------------------------------XXX-X--------X"),
    ("Z",   "----.XX----YYYY----YY-----XXXXXX------------------------------Y-XXXYX--Y-----X"),

    ("XYZ", "XX---.XZZX-YYYY----YY-----XXXXXX------------------------------Y-XXXYX--Y-----X"),
    ("XYZ", "XX---X.ZZ-XYYYY----YY-----XXXXXX------------------------------Y-XXXYX--Y-----X"),
    ("XYZ", "----ZZZ.X--YYYY----YY-----XXXXXX------------------------------Y-XXXYX--Y-----X"),
    ("XYZ", "----ZZZX.XXYYYY----YY-----XXXXXX------------------------------Y-XXXYX--Y-----X"),
    ("X",   "----Z-ZZ-.-YYYY----YY-----------------------------------------YZ---Y---Y------"),
    ("X",   "----ZZ-Z--.YYYY----YY-----------------------------------------YZ---Y---Y------"),

    ("YZX", "--YY-YYYY--.ZYY-Y--YYZXYYY------------------YYYYYYYYYYYY--------XXXYX--Y---Y--"),
    ("YZX", "--YY-YYYY--Z.YYYY----ZXYYY------------------YYYYYYYYYYYY--------XXXYX--Y---Y--"),
    ("YZX", "--Y----Y---YY.ZYYZ-Y--XYYY------------------------------------Y-XXXYX---YY-Y--"),
    ("YZX", "--Y----Y---YYZ.YYZ--Y-XYYY------------------------------------Y-XXXYX---YY-Y--"),
    ("Y",   "-----------Z---.-Z----X-----------------------------------------XXX-X---------"),
    ("YY",  "----------------.*X--ZX-----------------------------------------XXX-X---------"),
    ("ZZ",  "--Y----Y---YY---*.XYY-XYYY------------------------------------Y-XXXYX---YY-Y--"),
    ("X",   "--Y----Y---YY-----.YYZ-YYY-------------------------------------Z---Y---Y---Y--"),
    ("Y",   "------------Z-Z----.-ZX-----------------------------------------XXX-X---------"),
    ("Y",   "------------ZZ------.-X-----------------------------------------XXX-X---------"),
    ("Z",   "--YY-YYYY----YYY----Y.XYYY------------------YYYYYYYYYYYY--------XXXYX--Y---Y--"),
    ("X",   "--YY-YYYY-------------.YYY------------------YYYYYYYYYYYY------Y----Y------Y---"),
    ("Y",   "X--------XX------------.----X-X---Z-Z---Z-Z--------------------ZXXX-X-------X-"),
    ("Y",   "X--------XX-------------.-X----XZ----ZZ----Z-------------------ZXXX-X-------X-"),
    ("Y",   "X--------XX--------------.-X-X---Z-Z---Z-Z---------------------ZXXX-X-------X-"),
    ("X",   "-----------YYYY----YY-----.-----Z----ZZ----ZYY-Y--YYY-YY-----------Y-----Y----"),
    ("X",   "-----------YYYY----YY------.-----Z-Z---Z-Z--YY---YYYYYY------------Y------Y---"),
    ("X",   "-----------YYYY----YY-------.-----Z-Z---Z-Z--YYY--Y-YYYY-----------Y----Y-----"),
    ("X",   "-----------YYYY----YY--------.---Z-Z---Z-Z----YYY-YYYY-Y-----------Y------Y---"),
    ("X",   "-----------YYYY----YY---------.---Z-Z---Z-Z-Y---YY-YYYYY-----------Y----Y-----"),
    ("X",   "-----------YYYY----YY----------.Z----ZZ----Z--Y-YYYY-YYY-----------Y-----Y----"),
    ("ZZ",  "X--------XXYYYY----YY--Y-Y------.-----------YY--YY-*YYY---X-----XXXYX----Y--X-"),
    ("ZZ",  "X--------XXYYYY----YY--YY--------.----------YYYY--*-Y-YY----X---XXXYX-----Y-X-"),
    ("ZZ",  "X--------XXYYYY----YY---YY--------.-----------YYYYYY-*-YX-------XXXYX---Y---X-"),
    ("ZZ",  "X--------XXYYYY----YY--YY----------.--------YYYY--Y-*-YY-----X--XXXYX-----Y-X-"),
    ("ZZ",  "X--------XXYYYY----YY---YY----------.---------YYYYYY-Y-*-X------XXXYX---Y---X-"),
    ("ZZ",  "X--------XXYYYY----YY--Y-Y-----------.------YY--YY-YYY*----X----XXXYX----Y--X-"),
    ("ZZ",  "X--------XXYYYY----YY----Y-X----------.-----YY--*YYYYYY---------XXXYX----Y--X-"),
    ("ZZ",  "X--------XXYYYY----YY---Y-X------------.----YY*Y--YYY-YY--------XXXYX-----Y-X-"),
    ("ZZ",  "X--------XXYYYY----YY----Y---X----------.-----YYY*YYYY-Y--------XXXYX---Y---X-"),
    ("ZZ",  "X--------XXYYYY----YY--Y----X------------.--*YYY--Y-YYYY--------XXXYX-----Y-X-"),
    ("ZZ",  "X--------XXYYYY----YY---Y------X----------.---Y*YYYY-YYY--------XXXYX---Y---X-"),
    ("ZZ",  "X--------XXYYYY----YY--Y------X------------.Y*--YY-YYYYY--------XXXYX----Y--X-"),
    ("YY",  "X--------XX-----------------X-----Z-Z---Z*Z-.-------------------XXX-X-------X-"),
    ("YY",  "X--------XX-------------------X---Z-Z---Z-Z*-.------------------XXX-X-------X-"),
    ("YY",  "X--------XX---------------X-----Z----ZZ*---Z--.-----------------XXX-X-------X-"),
    ("YY",  "X--------XX--------------------XZ----ZZ---*Z---.----------------XXX-X-------X-"),
    ("YY",  "X--------XX----------------X-----Z-Z--*Z-Z------.---------------XXX-X-------X-"),
    ("YY",  "X--------XX------------------X---Z-Z---Z*Z-------.--------------XXX-X-------X-"),
    ("YY",  "X--------XX---------------------Z*---Z-----Z------.---------X---XXX-X-------X-"),
    ("YY",  "X--------XX---------------------*Z-Z-----Z---------.------X-----XXX-X-------X-"),
    ("YY",  "X--------XX-----------------------Z*Z-----Z---------.--------X--XXX-X-------X-"),
    ("YY",  "X--------XX----------------------Z*Z---Z-------------.--X-------XXX-X-------X-"),
    ("YY",  "X--------XX-----------------------Z-Z*--Z-------------.----X----XXX-X-------X-"),
    ("YY",  "X--------XX---------------------Z---*ZZ----------------.-X------XXX-X-------X-"),
    ("X",   "-----------YYYY----YY---YY-------Z-Z---Z------YYYYYY---Y.----------Y------Y---"),
    ("X",   "-----------YYYY----YY---YY------Z----ZZ-------YYYYYY-Y---.---------Y-----Y----"),
    ("X",   "-----------YYYY----YY--Y-Y-------Z-Z-----Z--YY--YY--YYY---.--------Y------Y---"),
    ("X",   "-----------YYYY----YY--Y-Y--------Z-Z---Z---YY--YY-YYY-----.-------Y----Y-----"),
    ("X",   "-----------YYYY----YY--YY-------Z----Z-----ZYYYY----Y-YY----.------Y-----Y----"),
    ("X",   "-----------YYYY----YY--YY---------Z-Z-----Z-YYYY--Y---YY-----.-----Y----Y-----"),
    ("Y",   "------------------X-------XXXXXX------------------------------.ZXXX-X-------X-"),
    ("Z",   "--Y----Y---YYYY----YY-----XXXXXX-------------------------------.XXXYX--Y---YX-"), // w

    ("XYZ", "XX---XXXXXXXXXX---X---X---XXXXXX------------------------XXXXXX--.YXX-Y-YYYY-XX"),
    ("XYZ", "XX---XXXXXXXXXX---X---X---XXXXXX------------------------XXXXXX--Y.XYX-XYYYY---"),
    ("XYZ", "-X---XXXX--XXXX---X---X---XXXXXX------------------------XXXXXX--XX.Y-YX----Y--"),
    ("XYZ", "--YY-YYYY--YYYYYY--YY--YYY------------------YYYYYYYYYYYY------Y-XYY.X-X----YXX"),
    ("X",   "----------------------------------------------------------------Y-Y-.--YYYY---"),
    ("Y",   "XX---XXXXXXXXXX---X---X---XXXXXX------------------------XXXXXX---X-X-.X-------"),
    ("X",   "--YY-YYYY--YYYYYY--YY--YYY------------------YYYYYYYYYYYY------Y-Y-----.-------"),
    ("Y",   "-------------XX-------X---XXXXXX------------------------XXXXXX----XX--X.------"),
    ("Y",   "XX---XXXXXXXX-----X---X---XX-X-X------------------------XXX-X-----XX--X-.-----"),
    ("Y",   "XX---XXXXXXXX-----X---X----XXXX-------------------------X-XX-X----XX--X--.----"),
    ("Y",   "XX---XXXXXXXXXX---X-------X-X-XX-------------------------X-XXX----XX--X---.---"),
    ("Y",   "-X---XXXX-------------X---XXXXXX------------------------XXXXXX--XX--X-X----.--"),
    ("X",   "--YY-YYYY--YYYYYY--YY--------------------------------------------YY--Y-YYYYY.-"),
    ("X",   "-----------YYYYYY--YY--YYY------------------YYYYYYYYYYYY------Y--YY--Y-YYYYY-."),
];

pub(crate) fn diagram() -> (Vec<usize>, Vec<Vec<bool>>, usize) {
    let mut points = Vec::new();
    for (i, &(labels, row)) in GROUPS.iter().enumerate() {
        assert_eq!(row.len(), GROUPS.len());
        assert_eq!(row.as_bytes()[i], b'.');
        let size = if labels.len() == 3 { 15 } else { labels.len() };
        for (k, label) in labels.bytes().cycle().take(size).enumerate() {
            points.push((i, k, label));
        }
    }
    let w = points.iter().position(|p| p.0 == W_GROUP).unwrap();
    let class: Vec<usize> = points.iter().map(|p| (p.2 - b'X') as usize).collect();
    let mut edge = vec![vec![false; points.len()]; points.len()];
    for (i, &(a, k, c)) in points.iter().enumerate() {
        for (j, &(b, l, d)) in points.iter().enumerate() {
            if c == d {
                continue;
            }
            edge[i][j] = match GROUPS[a].1.as_bytes()[b] {
                b'.' => matches!((15 + l - k) % 15, 1 | 2 | 4 | 8),
                b'-' => false,
                b'*' => (k != l) ^ (a > b),
                label => label == d,
            };
        }
    }
    audit(&class, &edge, w);
    (class, edge, w)
}

fn audit(class: &[usize], edge: &[Vec<bool>], w: usize) {
    let n = class.len();
    assert_eq!(&class[..5], &[0, 0, 1, 1, 2]);
    assert_eq!(class[w], 2);
    for i in 0..5 {
        assert_eq!(edge[i][w], i == 0);
        assert_eq!(edge[w][i], i == 2);
        assert!(!edge[i][..5].iter().any(|&e| e));
    }

    // Check the triangle laws for every possible old edge. Three distinct
    // classes meeting a new point have at most one pair of old points.
    let may_send = |i: usize, j: usize| {
        if i < 5 && j < 5 {
            class[i] != class[j] && (i, j) != (2, 0) && (i, j) != (0, 3)
        } else {
            edge[i][j]
        }
    };
    for i in 0..n {
        for j in 0..n {
            if edge[i][j] {
                assert_ne!(class[i], class[j]);
                assert!(!edge[j][i]);
            }
            if !may_send(i, j) {
                continue;
            }
            for k in 0..n {
                if k.max(i).max(j) < 5 || class[k] == class[i] || class[k] == class[j] {
                    continue;
                }
                assert!(!(may_send(j, k) && may_send(k, i)));
                if may_send(i, k) {
                    assert!(edge[j][k] || edge[k][j]);
                }
            }
        }
    }

    // Use only x and T as inhabited profiles. The residual witnesses use
    // an old predecessor in either opposite class, or an old successor of
    // a point in X, via a group with uniform contacts to the entire class.
    let available = |k: usize| k >= 5 || k == 0 || k == 2;
    let all_old = |d: usize, p: &dyn Fn(usize) -> bool| (0..5).filter(|&k| class[k] == d).all(p);
    for i in 0..n {
        if i >= 5 {
            assert!((0..n).any(|k| available(k) && edge[i][k]));
            for d in 0..3 {
                assert!(
                    d == class[i] || (0..n).any(|k| available(k) && class[k] == d && edge[k][i])
                );
            }
        }
        for j in 0..n {
            if i == j || i.max(j) < 5 {
                continue;
            }
            if class[i] == class[j] {
                let path = (0..n).any(|k| available(k) && edge[i][k] && edge[k][j]);
                let from_x = i < 2 && (2..5).all(|k| edge[k][j]);
                let to_y =
                    class[j] == 1 && j < 5 && [0, 2].iter().any(|&d| all_old(d, &|k| edge[i][k]));
                assert!(path || from_x || to_y, "missing path {i} to {j}");
            }
            if edge[i][j] {
                let pred = (0..n).any(|k| available(k) && edge[k][i] && edge[k][j]);
                let old = i.min(j);
                let new = i.max(j);
                let d = 3 - class[i] - class[j];
                let via_old = ((2..4).contains(&old) || (old == 4 && d == 1))
                    && all_old(d, &|k| edge[k][new]);
                assert!(pred || via_old, "missing common predecessor of {i}, {j}");
            }
        }
    }
}

// Write the rows in both directions, so Lean can check all third points
// of a triangle by intersecting two bit sets. The checker also verifies
// that the two matrices are transposes.
fn bits(n: usize, f: impl Fn(usize) -> bool) -> String {
    let mut result = String::from("Cslib.RelationAlgebra.FastRef.words [\n");
    for base in (0..n).step_by(256) {
        result.push_str("    ");
        let mut words = Vec::new();
        for lo in (base..n.min(base + 256)).step_by(64) {
            let word = (lo..n.min(lo + 64)).fold(0u64, |acc, i| acc | ((f(i) as u64) << (i - lo)));
            words.push(format!("0x{word:016x}"));
        }
        result.push_str(&words.join(", "));
        if base + 256 < n {
            result.push_str(",\n");
        }
    }
    result.push(']');
    result
}

pub(crate) fn proof() -> String {
    use std::fmt::Write;
    let (class, edges, w) = diagram();
    let n = class.len();
    let mut text = format!(
        "
set_option Elab.async false

private noncomputable def extension1042 : RA1042.Table where
  n := {n}
  w := {w}
  x := {}
  y := {}
  rows := {}
  cols := {}
",
        bits(n, |i| class[i] == 0),
        bits(n, |i| class[i] == 1),
        bits(n * n, |i| edges[i / n][i % n]),
        bits(n * n, |i| edges[i % n][i / n]),
    );
    let mut last = "rows0".to_owned();
    for lo in (0..n).step_by(8) {
        let hi = n.min(lo + 8);
        writeln!(
            text,
            "
private theorem rows{lo} : extension1042.Covered {lo} {hi} :=
  extension1042.covered (by decide +kernel)"
        )
        .unwrap();
        if lo != 0 {
            writeln!(
                text,
                "
private theorem first{hi} : extension1042.Covered 0 {hi} :=
  extension1042.join {last} rows{lo}"
            )
            .unwrap();
            last = format!("first{hi}");
        }
    }
    writeln!(
        text,
        "
/-- TODO -/
theorem representable_ra1042 : Representable (ComplexAlgebra ra1042) :=
  extension1042.representable (by decide +kernel) {last}"
    )
    .unwrap();
    text
}
