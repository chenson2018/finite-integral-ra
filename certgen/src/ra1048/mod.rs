//! Nonrepresentability of 1048. The ordinary games on at most eight
//! pebbles are linked by a search over sixty anchors of size eight.
//!
//! The three lists supply positions in search order. The generator
//! reconstructs the challenges, all legal replies and their maps to prior
//! positions. Only reachable steps are sent to the reducer. In particular
//! no line of a list is imported into Lean as an assumption.
//!
//! See the search notes in this directory for the origin of the lists.
mod frames;
mod local;
mod ordinary;
mod proof;
mod solver;
mod transfer;
use ordinary::*;

fn install(lib: &mut Library, input: &str) {
    for line in input.lines() {
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        let n = (2..=7).find(|n| n * (n - 1) / 2 == line.len()).unwrap();
        let mut c = 0;
        for d in line.bytes() {
            assert!((b'1'..=b'4').contains(&d));
            c = (c << 2) | (d - b'1') as u64
        }
        lib.add(Board::decode(n, c));
    }
}

pub(super) fn generate(mut output: impl FnMut(&str)) {
    let now = std::time::Instant::now();
    let verbose = std::env::var_os("CERTGEN_PROGRESS").is_some();
    let mut lib = Library::new();
    install(&mut lib, include_str!("initial.txt"));
    let prior = lib.len();
    install(&mut lib, include_str!("projected.txt"));
    let frontier = lib.len();
    install(&mut lib, include_str!("conclusion.txt"));
    let target = lib.add(Board::decode(2, 0));
    let mut n = 0;
    let save = |g: &Board, d: Option<Demand>, rs: &[Ref]| {
        output(&emit(n, g, d, rs));
        n += 1;
        if verbose && n % 10000 == 0 {
            eprintln!("emitted {n} {:.2}", now.elapsed().as_secs_f64())
        }
        n - 1
    };
    let frames = solver::calculate(&lib, prior);
    let mut ex = proof::Extract::new(&mut lib, &frames, prior, frontier, save);
    let id = ex.ordinary(target);
    if verbose {
        eprintln!(
            "1048 final line {id} in {:.3}s",
            now.elapsed().as_secs_f64()
        )
    }
}

pub fn run(args: &[String]) -> anyhow::Result<()> {
    // Bit b in entry (h,a) means xy=h, xz=a, yz=b is legal.
    let table = [
        [1, 2, 4, 8, 16],
        [2, 31, 30, 30, 14],
        [4, 30, 7, 26, 26],
        [16, 30, 26, 29, 22],
        [8, 22, 26, 14, 31],
    ];
    let stage = crate::network::Stage {
        name: "Edge",
        import: "Game",
        prior: None,
        conclusion: "M.Excluded",
    };
    crate::network::run(args, 1048, table, &[stage], |_, emit| generate(emit))
}
