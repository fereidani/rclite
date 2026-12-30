#!/bin/sh
# Run from the crate root to check ownership operations on an optimized build.
set -eu
ir="${CARGO_TARGET_DIR:-target}/ownership.ll"
cargo rustc --release --test ownership -- -Ccodegen-units=1 --emit="llvm-ir=$ir"

for name in rc_into_inner arc_into_inner rc_unwrap_or_clone arc_unwrap_or_clone; do
    body=$(sed -n "/^define .*@$name(/,/^}/p" "$ir")
    # Also fail if the wrapper disappears or the move is no longer inlined.
    if ! echo "$body" | grep -q 'llvm.memcpy.*8192'; then
        echo "Expected an inlined 8 KiB move in $name" >&2
        exit 1
    fi
    if echo "$body" | grep -Eq 'alloca \[[0-9]{4,} x i8\]'; then
        echo "Large stack temporary in $name" >&2
        exit 1
    fi
done

# The live original rules out uniqueness. Only overflow can need a store
# (restoring the constant maximum count before panicking).
body=$(sed -n '/^define .*@rc_clone_is_unique(/,/^}/p' "$ir")
if ! echo "$body" | grep -q 'ret i1 false' ||
    echo "$body" | grep -Eq 'store i[0-9]+ %'; then
    echo "Expected the temporary Rc clone and drop to cancel" >&2
    exit 1
fi
