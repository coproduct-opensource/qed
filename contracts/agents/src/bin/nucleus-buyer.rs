//! `nucleus-buyer DEPLOYMENT KEYFILE SELLER STATEMENT PROGRAM_HEX MAXIMUM_PRICE OUT_DIR`
//!   asks one seller directly (`buyer.rs`).
//! `nucleus-buyer post DEPLOYMENT BOARD KEYFILE STATEMENT PROGRAM_HEX MAXIMUM_PRICE BIND OUT_DIR`
//!   posts a task on the board and waits at its desk (`post.rs`).
//! `nucleus-buyer post-tasks DEPLOYMENT BOARD KEYFILE BIND OUT_DIR TASK.json [OUT_DIR TASK.json]...`
//!   posts each row's task once, journaled in its OUT_DIR, and follows every row
//!   to its end on one desk and one node (`tasks.rs`, `ladder.rs`).
//!   With `--plan` anywhere: reads the task files, board, key file, wallet, gas
//!   and journals, prints every effect and the first check that would stop each
//!   row, and writes, starts and sends nothing.
//! `nucleus-buyer task-withdraw DEPLOYMENT BOARD KEYFILE BIND OUT_DIR TASK.json [OUT_DIR TASK.json]...`
//!   withdraws the first row's post if nobody was signed for it; the other
//!   rows' journals are read for rule 8.
//! `nucleus-buyer task-refund DEPLOYMENT BOARD KEYFILE BIND OUT_DIR TASK.json [OUT_DIR TASK.json]...`
//!   refunds and claims back the first row's funded order past its delivery
//!   deadline; the other rows' journals are read for rule 8.
//! `nucleus-buyer statement REPO COMMIT PACKAGE ROW LEAN4EXPORT WORK_DIR OUT_DIR [LAKE]`
//!   generates and screens a ladder statement from a commit (`statement.rs`).
//! `nucleus-buyer deliveries-fetch NODE_ID OUT [BINDING]`
//!   fetches a desk's signed summary of delivery attempts (`deliveries.rs`).
fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    nucleus_commerce_agents::exit(match args.split_first() {
        Some((command, rest)) if command == "statement" => {
            nucleus_commerce_agents::statement::statement(rest)
        }
        Some((command, rest)) if command == "post" => nucleus_commerce_agents::post::post(rest),
        Some((command, rest)) if command == "post-tasks" => {
            nucleus_commerce_agents::tasks::post_tasks(rest)
        }
        Some((command, rest)) if command == "task-withdraw" => {
            nucleus_commerce_agents::tasks::task_withdraw(rest)
        }
        Some((command, rest)) if command == "task-refund" => {
            nucleus_commerce_agents::tasks::task_refund(rest)
        }
        Some((command, rest)) if command == "bounty" => {
            nucleus_commerce_agents::bounty::bounty(rest)
        }
        Some((command, rest)) if command == "bounty-close" => {
            nucleus_commerce_agents::bounty::bounty_close(rest)
        }
        Some((command, rest)) if command == "bounty-ledger" => {
            nucleus_commerce_agents::bounty::bounty_ledger(rest)
        }
        Some((command, rest)) if command == "deliveries-fetch" => {
            nucleus_commerce_agents::deliveries::deliveries_fetch(rest)
        }
        _ => nucleus_commerce_agents::buyer::buyer(&args),
    })
}
