//! `Window.Examples` (proofs/commerce/Window.lean), replayed against the
//! shared window with the model's numbers: `P = ⟨600, 10000, 60⟩`, offers
//! `(ticket, amount, arrival, fundBy)`, eligibility `now + lead ≤ fundBy`,
//! and `once` (an offer after a close with a winner opens nothing).
use super::*;

#[derive(Clone, Debug)]
struct O {
    ticket: u8,
    amount: u8,
    fund_by: u64,
}

impl Held for O {
    fn ticket(&self) -> Hash {
        [self.ticket; 32]
    }
    fn amount(&self) -> Hash {
        let mut a = [0; 32];
        a[31] = self.amount;
        a
    }
}

enum Ev {
    Offer(u8, u8, u64, u64),
    Tick(u64),
}

struct P {
    window: u64,
    fund_by: u64,
    lead: u64,
}

const MODEL: P = P {
    window: 600,
    fund_by: 10_000,
    lead: 60,
};

/// `Window.run` from `init`: what was signed for, and when it closed.
fn run(p: &P, es: &[Ev]) -> (Vec<u8>, Option<u64>) {
    let (mut now, mut open, mut signed, mut closed_at) = (0u64, None::<Window<O>>, vec![], None);
    let close = |now: u64,
                 open: &mut Option<Window<O>>,
                 signed: &mut Vec<u8>,
                 closed_at: &mut Option<u64>| {
        if closed_at.is_some() {
            return;
        }
        let Some(w) = open.take() else { return };
        if !w.due(now, p.window, p.fund_by) {
            *open = Some(w);
            return;
        }
        let c = w.close(|o| {
            if now + p.lead <= o.fund_by {
                Ok(())
            } else {
                Err(())
            }
        });
        if let Some((g, ())) = c.winner.and_then(|i| c.passing.into_iter().nth(i)) {
            signed.push(g.ticket);
            *closed_at = Some(now);
        }
    };
    for e in es {
        match *e {
            Ev::Tick(t) => {
                now = now.max(t);
                close(now, &mut open, &mut signed, &mut closed_at);
            }
            Ev::Offer(ticket, amount, arrival, fund_by) => {
                now = now.max(arrival);
                close(now, &mut open, &mut signed, &mut closed_at);
                if closed_at.is_some() || p.fund_by <= now {
                    continue;
                }
                let o = O {
                    ticket,
                    amount,
                    fund_by,
                };
                match &mut open {
                    Some(w) => {
                        w.admit(o);
                    }
                    None => open = Some(Window::open(now, o)),
                }
            }
        }
    }
    (signed, closed_at)
}

fn three() -> Vec<Ev> {
    vec![
        Ev::Offer(1, 30, 100, 9000),
        Ev::Offer(2, 25, 200, 9000),
        Ev::Offer(3, 25, 300, 9000),
        Ev::Tick(700),
    ]
}

#[test]
fn lowest_signed() {
    assert_eq!(run(&MODEL, &three()), (vec![2], Some(700)));
}

#[test]
fn nothing_before_close() {
    let es = [
        Ev::Offer(1, 30, 100, 9000),
        Ev::Offer(2, 25, 200, 9000),
        Ev::Tick(699),
    ];
    assert_eq!(run(&MODEL, &es).0, Vec::<u8>::new());
}

#[test]
fn late_offer_refused() {
    let mut es = three();
    es.extend([Ev::Offer(4, 1, 800, 9000), Ev::Tick(2000)]);
    assert_eq!(run(&MODEL, &es).0, vec![2]);
}

#[test]
fn stale_skipped() {
    let es = [
        Ev::Offer(1, 30, 100, 9000),
        Ev::Offer(2, 25, 200, 700),
        Ev::Offer(3, 25, 300, 9000),
        Ev::Tick(700),
    ];
    assert_eq!(run(&MODEL, &es).0, vec![3]);
}

#[test]
fn all_stale_reopens() {
    let es = [
        Ev::Offer(1, 30, 100, 650),
        Ev::Tick(700),
        Ev::Offer(5, 28, 800, 9000),
        Ev::Tick(1399),
        Ev::Tick(1400),
    ];
    assert_eq!(run(&MODEL, &es[..2]).0, Vec::<u8>::new());
    assert_eq!(run(&MODEL, &es[..4]).0, Vec::<u8>::new());
    assert_eq!(run(&MODEL, &es).0, vec![5]);
}

#[test]
fn closes_at_fund_by() {
    let early = P {
        window: 600,
        fund_by: 500,
        lead: 60,
    };
    let es = [Ev::Offer(1, 30, 100, 9000), Ev::Tick(500)];
    assert_eq!(run(&early, &es).1, Some(500));
}

/// The desk's dedupe: the same order offered again keeps its first arrival.
/// `Window.lean` holds a repeat as a second entry; the pick is the same,
/// because the repeat is the same amount and later.
#[test]
fn a_repeated_offer_keeps_its_first_arrival() {
    let mut w = Window::open(
        100,
        O {
            ticket: 1,
            amount: 30,
            fund_by: 9000,
        },
    );
    assert!(w.admit(O {
        ticket: 2,
        amount: 25,
        fund_by: 9000
    }));
    assert!(!w.admit(O {
        ticket: 1,
        amount: 30,
        fund_by: 9000
    }));
    assert_eq!(
        w.held().iter().map(|o| o.ticket).collect::<Vec<_>>(),
        vec![1, 2]
    );
    let c = w.close(|_| Ok::<(), ()>(()));
    assert_eq!(c.winner.map(|i| c.passing[i].0.ticket), Some(2));
    assert_eq!(c.passing.len(), 2);
}

/// Everything held lands in exactly one of `refused` and `passing`, in
/// arrival order; `winner` is `None` exactly when nothing passes.
#[test]
fn a_close_partitions_what_it_held() {
    let mut w = Window::open(
        0,
        O {
            ticket: 1,
            amount: 9,
            fund_by: 0,
        },
    );
    for (t, a) in [(2, 3), (3, 3), (4, 1)] {
        w.admit(O {
            ticket: t,
            amount: a,
            fund_by: 0,
        });
    }
    let c = w
        .clone()
        .close(|o| if o.ticket == 4 { Err(()) } else { Ok(()) });
    let tickets = |v: &[(O, ())]| v.iter().map(|(o, _)| o.ticket).collect::<Vec<_>>();
    assert_eq!(tickets(&c.passing), vec![1, 2, 3]);
    assert_eq!(
        c.refused.iter().map(|(o, _)| o.ticket).collect::<Vec<_>>(),
        vec![4]
    );
    assert_eq!(c.winner, Some(1));
    let none = w.close(|_| Err::<(), ()>(()));
    assert_eq!(
        (none.winner, none.passing.len(), none.refused.len()),
        (None, 0, 4)
    );
}
