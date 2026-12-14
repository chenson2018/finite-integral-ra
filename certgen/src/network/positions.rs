//! Reconstruct a network-game strategy from a list of excluded positions.
//! A position records only the upper triangle of the board. Each demand
//! and its justification are recovered from earlier positions.
use std::collections::HashMap;
use std::fmt::Write;

type Table = [[u8; 5]; 5];
const REV: [u8; 5] = [0, 1, 2, 4, 3];
const MAX_OLD: usize = 8;
type Vertices = [usize; MAX_OLD];
type Board = [[u8; MAX_OLD]; MAX_OLD];

// A prior position with one vertex set aside to be the new witness.
// old[i] is the vertex in the prior position at sorted index i.
struct Projection {
    id: usize,
    witness: usize,
    old: [u8; MAX_OLD],
    row: [u8; MAX_OLD],
}
type Index = HashMap<u64, Vec<Projection>>;

fn key(board: &Board, order: &[usize]) -> u64 {
    let mut k = 1;
    for (j, &y) in order.iter().enumerate() {
        for &x in &order[..j] {
            k = (k << 2) | (board[x][y] - 1) as u64;
        }
    }
    k
}

fn sorted(board: &Board, set: usize) -> (Vertices, Vertices, usize) {
    let mut p = [0; MAX_OLD];
    let mut d = [0; MAX_OLD];
    let mut n = 0;
    for i in 0..MAX_OLD {
        if set >> i & 1 == 0 {
            continue;
        }
        for &j in &p[..n] {
            d[i] += 1 << (4 * board[i][j]);
            d[j] += 1 << (4 * board[j][i]);
        }
        p[n] = i;
        n += 1;
    }
    p[..n].sort_unstable_by_key(|&i| (d[i], i));
    (p, d, n)
}

fn insert(index: &mut Index, board: &Board, n: usize, id: usize) {
    // Index every order of the vertices with the same degree vector.
    // This makes each query a single lookup after sorting.
    fn ties(p: &mut [usize], d: &Vertices, i: usize, visit: &mut impl FnMut(&[usize])) {
        if i == p.len() {
            return visit(p);
        }
        for j in i..p.len() {
            if d[p[i]] != d[p[j]] {
                break;
            }
            p.swap(i, j);
            ties(p, d, i + 1, visit);
            p.swap(i, j);
        }
    }
    for witness in 0..n {
        let (mut p, d, k) = sorted(board, ((1 << n) - 1) ^ (1 << witness));
        ties(&mut p[..k], &d, 0, &mut |p| {
            let mut projection = Projection {
                id,
                witness,
                old: [0; MAX_OLD],
                row: [0; MAX_OLD],
            };
            for (i, &x) in p.iter().enumerate() {
                projection.old[i] = x as u8;
                projection.row[i] = board[x][witness];
            }
            index.entry(key(board, p)).or_default().push(projection);
        });
    }
}

fn label(row: usize, x: usize) -> usize {
    1 + ((row >> (2 * x)) & 3)
}

fn extensions(table: &Table, board: &Board, n: usize) -> Vec<usize> {
    fn visit(table: &Table, board: &Board, n: usize, x: usize, row: usize, out: &mut Vec<usize>) {
        if x == n {
            return out.push(row);
        }
        let mut colors = 30u8;
        for i in 0..x {
            colors &= table[board[i][x] as usize][label(row, i)];
        }
        while colors != 0 {
            let h = colors.trailing_zeros() as usize;
            visit(table, board, n, x + 1, row | ((h - 1) << (2 * x)), out);
            colors &= colors - 1;
        }
    }
    let mut out = Vec::new();
    visit(table, board, n, 0, 0, &mut out);
    out
}

fn derive(table: &Table, index: &Index, board: &Board, n: usize, mut line: String) -> String {
    // Mark every extension containing a copy of an earlier position.
    // The two bits at x describe the label from x to the witness.
    let mut covered = vec![usize::MAX; 1 << (2 * n)];
    let mut maps = Vec::new();
    for set in 1..(1 << n) {
        let (p, _, k) = sorted(board, set);
        let Some(entries) = index.get(&key(board, &p[..k])) else {
            continue;
        };
        for entry in entries {
            let mut free = covered.len() - 1;
            let mut row = 0;
            let mut map = [0u8; MAX_OLD];
            map[entry.witness] = b'a' + n as u8;
            for (i, &x) in p[..k].iter().enumerate() {
                free ^= 3 << (2 * x);
                row |= (entry.row[i] as usize - 1) << (2 * x);
                map[entry.old[i] as usize] = b'a' + x as u8;
            }
            let mut extra = free;
            loop {
                if covered[row | extra] == usize::MAX {
                    covered[row | extra] = maps.len()
                }
                if extra == 0 {
                    break;
                }
                extra = (extra - 1) & free;
            }
            maps.push((entry.id, map, k + 1));
        }
    }
    // Prefer a demand with few replies. Any old witness or uncovered
    // legal extension disqualifies the demand.
    let rows = extensions(table, board, n);
    let mut best = None;
    for y in 1..n {
        for x in 0..y {
            let mut counts = [[0usize; 5]; 5];
            for z in 0..n {
                counts[board[x][z] as usize][board[y][z] as usize] = usize::MAX;
            }
            for &r in &rows {
                let t = &mut counts[label(r, x)][label(r, y)];
                *t = if covered[r] == usize::MAX {
                    usize::MAX
                } else {
                    t.saturating_add(1)
                };
            }
            for a in 1..5 {
                for b in 1..5 {
                    let candidate = (counts[a][b], x, y, a, b);
                    if counts[a][b] != usize::MAX
                        && (table[board[x][y] as usize][a] >> b) & 1 == 1
                        && best.is_none_or(|prev| candidate < prev)
                    {
                        best = Some(candidate);
                    }
                }
            }
        }
    }
    let (_, x, y, a, b) = best.unwrap_or_else(|| panic!("no winning demand for {line}"));
    write!(line, " {x}{y}{a}{b}").unwrap();
    for r in rows {
        if label(r, x) == a && label(r, y) == b {
            let (id, map, size) = maps[covered[r]];
            write!(line, " {id}+{}", std::str::from_utf8(&map[..size]).unwrap()).unwrap();
        }
    }
    line
}

fn generate(table: &Table, positions: &str, mut output: impl FnMut(&str)) {
    let mut index = Index::new();
    let mut last = "";
    for (id, code) in positions.lines().enumerate() {
        let n = (2..=MAX_OLD)
            .find(|n| n * (n - 1) / 2 == code.len())
            .unwrap();
        let mut board = [[0; MAX_OLD]; MAX_OLD];
        let mut colors = code.bytes();
        for j in 1..n {
            for i in 0..j {
                let h = colors.next().unwrap() - b'0';
                assert!((1..5).contains(&h));
                board[i][j] = h;
                board[j][i] = REV[h as usize];
                for t in 0..i {
                    assert_eq!(
                        table[board[t][i] as usize][board[t][j] as usize] >> h & 1,
                        1
                    );
                }
            }
        }
        output(&derive(
            table,
            &index,
            &board,
            n,
            format!("{id} {n} {code}"),
        ));
        insert(&mut index, &board, n, id);
        last = code;
    }
    assert_eq!(last, "1");
}

// The masks encode the cycles (h,b,a) at bit 25h + 5b + a, as in the
// catalogue. Only the type with converse [0,1,2,4,3] is supported here.
pub(crate) struct Game {
    pub number: usize,
    pub mask: u128,
    positions: &'static str,
}

pub(crate) const GAMES: &[Game] = &[
    Game {
        number: 362,
        mask: 0x1edf3d0ffada43b9fb135e77c5041041,
        positions: include_str!("../ra362/positions.txt"),
    },
    Game {
        number: 760,
        mask: 0x1afdbd0fe9de459dfe13dee6c5041041,
        positions: include_str!("../ra760/positions.txt"),
    },
    Game {
        number: 771,
        mask: 0x1afdbd0fe9de459ddd13ded745041041,
        positions: include_str!("../ra771/positions.txt"),
    },
    Game {
        number: 783,
        mask: 0x1afdbd0fe9de459dbf13def745041041,
        positions: include_str!("../ra783/positions.txt"),
    },
    Game {
        number: 1248,
        mask: 0x16dfbd0fbade43bdbe13dee6c5041041,
        positions: include_str!("../ra1248/positions.txt"),
    },
];

impl Game {
    pub fn proof_name(&self) -> &'static str {
        // An eight-vertex position has 28 edges and may need a ninth vertex.
        if self.positions.lines().any(|code| code.len() == 28) {
            "nine-point-game"
        } else {
            "eight-point-game"
        }
    }

    pub fn run(&self, args: &[String]) -> anyhow::Result<()> {
        // For xy = h and xz = a, bit b of table[h][a] permits yz = b.
        let table: Table = std::array::from_fn(|h| {
            std::array::from_fn(|a| {
                (0..5).fold(0, |row, b| {
                    row | (((self.mask >> (25 * h + 5 * b + a)) & 1) as u8) << b
                })
            })
        });
        let stage = super::Stage {
            name: "Edge",
            import: "Game",
            prior: None,
            conclusion: "M.Excluded",
        };
        super::run(args, self.number, table, &[stage], |_, emit| {
            generate(&table, self.positions, emit)
        })
    }
}
