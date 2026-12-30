# RcLite: small, fast, and memory-friendly reference counting

[![Crates.io][crates-badge]][crates-url]
[![Documentation][doc-badge]][doc-url]
[![MIT licensed][mit-badge]][mit-url]
[![Apache 2 licensed][apache-badge]][apache-url]

[crates-badge]: https://img.shields.io/crates/v/rclite.svg?style=for-the-badge
[crates-url]: https://crates.io/crates/rclite
[mit-badge]: https://img.shields.io/badge/license-MIT-blue.svg?style=for-the-badge
[apache-badge]: https://img.shields.io/badge/license-Apache2-orange.svg?style=for-the-badge
[mit-url]: https://github.com/fereidani/rclite/blob/master/LICENSE-MIT
[apache-url]: https://github.com/fereidani/rclite/blob/master/LICENSE-APACHE
[doc-badge]: https://img.shields.io/docsrs/rclite?style=for-the-badge
[doc-url]: https://docs.rs/rclite

RcLite provides single-threaded `Rc` and thread-safe `Arc` for sized values. Each allocation stores the value first, followed by a single strong reference count. This keeps the data at offset zero and saves the space a weak count would occupy.

## Why use RcLite?

- Smaller counters than the standard library on 64-bit targets
- Familiar `std::rc::Rc` and `std::sync::Arc` APIs
- Supports `no_std` with `alloc`

## Why not use RcLite?

- It does not provide weak references
- It does not support data as DSTs
- On 64-bit targets the maximum strong count of an `Rc` is `u32::MAX` (4,294,967,295). On smaller targets the limit is `usize::MAX` by default, or the maximum of the smaller counter selected below. `Arc` stops slightly earlier, at `MAX - 512` on 64-bit targets and `MAX - 64` on 32-bit targets. Cloning at the limit panics.

## Comparison

|                            | rclite::{Arc,Rc} | std::\*::{Arc,Rc} |
| -------------------------- | :--------------: | :---------------: |
| Counters on 64-bit systems |     4 bytes      |     16 bytes      |
| Counters on 32-bit systems |   4 or 2 bytes   |      8 bytes      |
| Counters on 16-bit systems |   2 or 1 bytes   |      4 bytes      |
| Weak References            |        ❌        |        ✅         |
| DST Support                |        ❌        |        ✅         |

The table shows counter storage. Alignment and allocator rounding also affect memory use. For example, on x86-64 with Rust 1.101, both RcLite types request 8 bytes for a `u32` and 16 bytes for a `u64`. The corresponding standard library types request 24 bytes in both cases. A `Box<u32>` requests 4 bytes.

Run `cargo bench --bench unwrap` to compare extraction for small and large values, including shared and unique ownership.

### Features

By default, RcLite uses a counter size of half the word size for 64-bit systems, with the `usize-for-small-platforms` feature enabled. This is because overflowing a 32-bit counter is harder compared to overflowing 16-bit counters. If you wish to use the half register size on other platforms, you can disable the default features by setting `default-features = false`. This will result in the use of 16-bit counters on 32-bit platforms and 8-bit counters on 16-bit platforms.

## Contributing

Before contributing, please read my [contribution rules](https://github.com/fereidani/contribution-rules).
