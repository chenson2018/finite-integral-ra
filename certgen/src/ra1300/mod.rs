//! Generate the two finite network obstructions used by the geometry of 1300.
use crate::network::{self, Stage};
mod diamond;
mod square;

pub fn run(args: &[String]) -> anyhow::Result<()> {
    // Bit b in entry (h,a) means xy=h, xz=a, yz=b is legal.
    let table = [
        [1, 2, 4, 8, 16],
        [2, 27, 28, 30, 30],
        [4, 28, 31, 30, 30],
        [16, 30, 30, 7, 14],
        [8, 30, 30, 22, 7],
    ];
    let stages = [
        Stage {
            name: "Square",
            import: "Game",
            prior: None,
            conclusion: "M.Excluded 8",
        },
        Stage {
            name: "Diamond",
            import: "Square",
            prior: Some("noSquare"),
            conclusion: "M.Excluded 2",
        },
    ];
    network::run(args, 1300, table, &stages, |name, emit| match name {
        "Square" => square::generate(emit),
        "Diamond" => diamond::generate(emit),
        _ => unreachable!(),
    })
}
