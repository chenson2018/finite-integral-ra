//! Recover the eight-point game for 771. The discovery search is described in SEARCH.md.

// For xy = h and xz = a, bit b of TABLE[h][a] permits yz = b.
const TABLE: [[u8; 5]; 5] = [
    [1, 2, 4, 8, 16],
    [2, 29, 26, 30, 30],
    [4, 26, 29, 14, 22],
    [16, 30, 22, 31, 26],
    [8, 30, 14, 26, 31],
];

pub fn run(args: &[String]) -> anyhow::Result<()> {
    crate::network::positions::run(args, 771, TABLE, include_str!("positions.txt"))
}
