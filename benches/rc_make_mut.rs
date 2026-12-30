use criterion::{criterion_group, criterion_main, Criterion};
use rclite::{Arc as ArcLite, Rc as RcLite};
use std::{rc::Rc, sync::Arc};

fn bench_rc_make_mut_unique(c: &mut Criterion) {
    {
        let mut rc = RcLite::new(42);
        c.bench_function("rclite_make_mut_unique", |b| {
            b.iter(|| {
                let mut_ref = RcLite::make_mut(&mut rc);
                *mut_ref = !*mut_ref;
            })
        });
    }
    {
        let mut rc = Rc::new(42);
        c.bench_function("rc_make_mut_unique", |b| {
            b.iter(|| {
                let mut_ref = Rc::make_mut(&mut rc);
                *mut_ref = !*mut_ref;
            })
        });
    }
}

fn bench_rc_make_mut_not_unique(c: &mut Criterion) {
    {
        let rc = RcLite::new(42);

        c.bench_function("rclite_make_mut_not_unique", |b| {
            b.iter(|| {
                let mut rc_clone = RcLite::clone(&rc);
                let mut_ref = RcLite::make_mut(&mut rc_clone);
                *mut_ref = !*mut_ref;
                rc_clone
            })
        });

        assert_eq!(*rc, 42);
    }
    {
        let rc = Rc::new(42);

        c.bench_function("rc_make_mut_not_unique", |b| {
            b.iter(|| {
                let mut rc_clone = Rc::clone(&rc);
                let mut_ref = Rc::make_mut(&mut rc_clone);
                *mut_ref = !*mut_ref;
                rc_clone
            })
        });
        assert_eq!(*rc, 42);
    }
}

// Exercise the fast path with a value that has a nontrivial destructor.
#[allow(clippy::incompatible_msrv)]
fn bench_make_mut_string(c: &mut Criterion) {
    let mut group = c.benchmark_group("make_mut_unique_string");
    macro_rules! bench {
        ($name:literal, $ptr:ident) => {{
            let mut value = $ptr::new(String::with_capacity(64));
            group.bench_function($name, |b| {
                b.iter(|| {
                    let s = $ptr::make_mut(&mut value);
                    s.push('x');
                    std::hint::black_box(&*s);
                    s.clear();
                })
            });
        }};
    }
    bench!("rclite::Rc", RcLite);
    bench!("std::rc::Rc", Rc);
    bench!("rclite::Arc", ArcLite);
    bench!("std::sync::Arc", Arc);
}

criterion_group!(
    benches,
    bench_rc_make_mut_unique,
    bench_rc_make_mut_not_unique,
    bench_make_mut_string,
);

criterion_main!(benches);
