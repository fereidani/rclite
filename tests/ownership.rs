use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};

struct Tracked<'a> {
    data: Box<u8>,
    clones: &'a Cell<usize>,
    drops: &'a Cell<usize>,
}

impl Clone for Tracked<'_> {
    fn clone(&self) -> Self {
        self.clones.set(self.clones.get() + 1);
        Self {
            data: self.data.clone(),
            ..*self
        }
    }
}

impl Drop for Tracked<'_> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

struct PanicOnClone {
    _data: Box<u8>,
}

impl Clone for PanicOnClone {
    fn clone(&self) -> Self {
        panic!("clone failed")
    }
}

macro_rules! ownership_tests {
    ($module:ident, $ptr:ident, $into_inner:ident, $unwrap_or_clone:ident) => {
        mod $module {
            use super::*;
            use rclite::$ptr;

            #[test]
            fn make_mut_clones_only_while_shared() {
                let original = $ptr::new(String::from("a"));
                let mut copy = original.clone();
                $ptr::make_mut(&mut copy).push('b');
                let address = $ptr::as_ptr(&copy);
                $ptr::make_mut(&mut copy).push('c');
                assert_eq!($ptr::as_ptr(&copy), address);
                assert_eq!(&*original, "a");
                assert_eq!(&*copy, "abc");
                assert_eq!($ptr::strong_count(&original), 1);
                assert_eq!($ptr::strong_count(&copy), 1);
            }

            #[test]
            fn make_mut_preserves_owners_on_panic() {
                let original = $ptr::new(PanicOnClone { _data: Box::new(0) });
                let mut copy = original.clone();
                assert!(catch_unwind(AssertUnwindSafe(|| {
                    $ptr::make_mut(&mut copy);
                }))
                .is_err());
                assert!($ptr::ptr_eq(&original, &copy));
                assert_eq!($ptr::strong_count(&original), 2);
            }

            #[test]
            fn extract_moves_or_clones_once() {
                let clones = Cell::new(0);
                let drops = Cell::new(0);
                let value = $ptr::new(Tracked {
                    data: Box::new(0),
                    clones: &clones,
                    drops: &drops,
                });
                assert!($ptr::into_inner(value.clone()).is_none());
                let copy = $ptr::unwrap_or_clone(value.clone());
                assert_eq!($ptr::strong_count(&value), 1);
                let original = $ptr::unwrap_or_clone(value);
                let original = $ptr::into_inner($ptr::new(original)).unwrap();
                assert_eq!(clones.get(), 1);
                assert_eq!(drops.get(), 0);
                drop(copy);
                drop(original);
                assert_eq!(drops.get(), 2);
            }

            // Cloning releases the other owner, so make_mut drops the last old handle.
            struct PanicOnDrop {
                other: std::rc::Rc<Cell<Option<$ptr<PanicOnDrop>>>>,
                is_copy: bool,
            }

            impl Clone for PanicOnDrop {
                fn clone(&self) -> Self {
                    drop(self.other.take());
                    Self {
                        other: self.other.clone(),
                        is_copy: true,
                    }
                }
            }

            impl Drop for PanicOnDrop {
                fn drop(&mut self) {
                    if !self.is_copy {
                        panic!("drop failed")
                    }
                }
            }

            #[test]
            fn make_mut_installs_copy_before_dropping_original() {
                let other = std::rc::Rc::new(Cell::new(None));
                let mut value = $ptr::new(PanicOnDrop {
                    other: other.clone(),
                    is_copy: false,
                });
                other.set(Some(value.clone()));
                assert!(catch_unwind(AssertUnwindSafe(|| {
                    $ptr::make_mut(&mut value);
                }))
                .is_err());
                assert!(value.is_copy);
                assert_eq!($ptr::strong_count(&value), 1);
            }

            // Give tests/check-codegen.sh stable names for the large moves.
            type Large = [u8; 8192];

            #[inline(never)]
            #[no_mangle]
            pub fn $into_inner(value: $ptr<Large>) -> Option<Large> {
                $ptr::into_inner(value)
            }

            #[inline(never)]
            #[no_mangle]
            pub fn $unwrap_or_clone(value: $ptr<Large>) -> Large {
                $ptr::unwrap_or_clone(value)
            }

            #[test]
            fn extract_large_value() {
                let value = $ptr::new([42u8; 8192]);
                let other = $ptr::try_unwrap(value.clone()).unwrap_err();
                assert!($ptr::ptr_eq(&value, &other));
                assert!($into_inner(other).is_none());
                assert_eq!($unwrap_or_clone(value.clone()), [42; 8192]);
                assert_eq!($unwrap_or_clone(value), [42; 8192]);
                assert_eq!($into_inner($ptr::new([42; 8192])).unwrap(), [42; 8192]);
            }
        }
    };
}

ownership_tests!(rc, Rc, rc_into_inner, rc_unwrap_or_clone);
ownership_tests!(arc, Arc, arc_into_inner, arc_unwrap_or_clone);

// Keep clone, uniqueness check and drop together for tests/check-codegen.sh.
#[inline(never)]
#[no_mangle]
pub fn rc_clone_is_unique(value: &rclite::Rc<usize>) -> bool {
    let mut copy = value.clone();
    rclite::Rc::get_mut(&mut copy).is_some()
}

#[test]
fn temporary_clone_is_shared() {
    let value = rclite::Rc::new(1);
    assert!(!rc_clone_is_unique(&value));
    assert_eq!(rclite::Rc::strong_count(&value), 1);
}
