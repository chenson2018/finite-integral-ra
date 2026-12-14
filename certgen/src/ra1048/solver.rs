//! Build the finite obstruction in rounds. All cross-frame lookups
//! in a round consult an immutable snapshot from its beginning.
use super::frames::*;
use super::local::*;
use super::ordinary::*;
use super::transfer::*;
fn parallel(
    frames: &mut [Frame],
    locals: &mut [Local],
    f: impl Fn(usize, &mut Frame, &mut Local) + Sync,
) {
    let n = std::env::var("CERTGEN_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(2)
        .clamp(1, frames.len());
    let work = std::sync::Mutex::new(frames.iter_mut().zip(locals).enumerate());
    std::thread::scope(|scope| {
        for _ in 0..n {
            scope.spawn(|| loop {
                let task = work.lock().unwrap().next();
                let Some((i, (g, l))) = task else { break };
                f(i, g, l)
            });
        }
    });
}
pub fn calculate(lib: &Library, end: usize) -> Vec<Frame> {
    let started = std::time::Instant::now();
    let mut frames: Vec<_> = anchors().into_iter().map(Frame::new).collect();
    let base = Filter::new(lib, 0, end);
    let mut locals = frames
        .iter_mut()
        .map(|f| {
            base.apply(f, 1);
            Local::new(f)
        })
        .collect::<Vec<_>>();
    drop(base);
    let verbose = std::env::var_os("CERTGEN_PROGRESS").is_some();
    parallel(&mut frames, &mut locals, |i, f, l| {
        l.prune(f, 1);
        if verbose {
            eprintln!(
                "init {i} {} {:.3}",
                if f.root == LIVE { l.mass() } else { 0 },
                started.elapsed().as_secs_f64()
            )
        }
    });
    for turn in 1..128 {
        if verbose {
            let active = frames.iter().filter(|f| f.root == LIVE).count();
            let count = frames
                .iter()
                .zip(&locals)
                .filter(|(f, _)| f.root == LIVE)
                .map(|(_, l)| l.mass())
                .sum::<usize>();
            eprintln!(
                "start {turn} roots {active} mass {count} wall {:.3}",
                started.elapsed().as_secs_f64()
            );
        }
        let snapshot = Transfers::new(&frames, &locals);
        let rank = turn * STEP;
        let removed = std::sync::atomic::AtomicUsize::new(0);
        parallel(&mut frames, &mut locals, |_, f, l| {
            if f.root != LIVE {
                return;
            }
            let moves = snapshot.rejects(f, l);
            if moves.is_empty() {
                return;
            }
            removed.fetch_add(moves.len(), std::sync::atomic::Ordering::Relaxed);
            for (p, q, h) in moves {
                l.remove(f, p, q, h, rank)
            }
            l.prune(f, rank);
        });
        let count = removed.into_inner();
        if verbose {
            eprintln!(
                "remove {turn} {count} wall {:.3}",
                started.elapsed().as_secs_f64()
            )
        }
        if count == 0 {
            return frames;
        }
    }
    panic!("1048 did not stabilize within the timestamp range")
}
