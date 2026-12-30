// The standard library comparison uses unwrap_or_clone, stable in Rust 1.76.
#![allow(clippy::incompatible_msrv)]

use criterion::{criterion_group, criterion_main, BatchSize, Criterion};
use std::hint::black_box;

fn extract(c: &mut Criterion) {
    macro_rules! bench {
        ($name:literal, $ptr:ident, $size:literal) => {{
            let mut group = c.benchmark_group(concat!($name, "/", $size));
            let data = [42u8; $size];
            // Keep allocation outside the timing and observe the result by
            // reference so the benchmark doesn't add another large copy.
            let batch = BatchSize::NumIterations(8);
            group.bench_function("into_inner", |b| {
                b.iter_batched(
                    || $ptr::new(data),
                    |p| {
                        black_box(&$ptr::into_inner(p));
                    },
                    batch,
                )
            });
            group.bench_function("unwrap_or_clone_unique", |b| {
                b.iter_batched(
                    || $ptr::new(data),
                    |p| {
                        black_box(&$ptr::unwrap_or_clone(p));
                    },
                    batch,
                )
            });
            let shared = $ptr::new(data);
            group.bench_function("unwrap_or_clone_shared", |b| {
                b.iter_batched(
                    || shared.clone(),
                    |p| {
                        black_box(&$ptr::unwrap_or_clone(p));
                    },
                    batch,
                )
            });
        }};
    }

    use rclite::{Arc, Rc};
    use std::{rc::Rc as StdRc, sync::Arc as StdArc};
    bench!("rclite::Rc", Rc, 4);
    bench!("std::rc::Rc", StdRc, 4);
    bench!("rclite::Arc", Arc, 4);
    bench!("std::sync::Arc", StdArc, 4);
    bench!("rclite::Rc", Rc, 8192);
    bench!("std::rc::Rc", StdRc, 8192);
    bench!("rclite::Arc", Arc, 8192);
    bench!("std::sync::Arc", StdArc, 8192);
}

criterion_group!(benches, extract);
criterion_main!(benches);
