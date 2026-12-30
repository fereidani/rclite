use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;

use rclite::Arc;

#[test]
fn simple() {
    let a = Arc::new(!0usize);
    drop(a);
}

#[cfg(miri)]
const THREAD_COUNT: usize = 2;
#[cfg(not(miri))]
const THREAD_COUNT: usize = 8;

#[test]
fn multithread() {
    let a = Arc::new(!0usize);
    let mut handles = Vec::new();
    for _ in 0..THREAD_COUNT {
        let a = a.clone();
        handles.push(thread::spawn(move || assert_eq!(*a, !0)));
    }
    for handle in handles {
        handle.join().unwrap();
    }
    assert_eq!(Arc::strong_count(&a), 1);
}

#[test]
fn multi_multithread() {
    let a = Arc::new(!0usize);
    let mut handles = Vec::new();
    for _ in 0..THREAD_COUNT {
        let a = a.clone();
        handles.push(thread::spawn(move || {
            let mut children = Vec::new();
            for _ in 0..THREAD_COUNT {
                let a = a.clone();
                children.push(thread::spawn(move || assert_eq!(*a, !0)));
            }
            for child in children {
                child.join().unwrap();
            }
        }));
    }
    for handle in handles {
        handle.join().unwrap();
    }
    assert_eq!(Arc::strong_count(&a), 1);
}

#[test]
fn into_inner_has_one_winner_and_sees_prior_writes() {
    let flags = (0..THREAD_COUNT)
        .map(|_| AtomicBool::new(false))
        .collect::<Vec<_>>();
    let owners = vec![Arc::new(flags); THREAD_COUNT];
    let mut handles = Vec::new();
    for (index, owner) in owners.into_iter().enumerate() {
        handles.push(thread::spawn(move || {
            owner[index].store(true, Ordering::Relaxed);
            if let Some(flags) = Arc::into_inner(owner) {
                // Check here, before join can provide any synchronization.
                assert!(flags.iter().all(|flag| flag.load(Ordering::Relaxed)));
                true
            } else {
                false
            }
        }));
    }
    let winners = handles
        .into_iter()
        .map(|handle| handle.join().unwrap() as usize)
        .sum::<usize>();
    assert_eq!(winners, 1);
}

#[test]
fn drop_synchronizes_without_join() {
    let a = Arc::new(!0usize);
    let b = a.clone();
    let handle = thread::spawn(move || assert_eq!(*b, !0));
    // Drop before join, which would supply the synchronization itself.
    drop(a);
    handle.join().unwrap();
}

#[test]
fn get_mut_synchronizes_with_dropped_owners() {
    let mut a = Arc::new(0usize);
    let b = a.clone();
    let handle = thread::spawn(move || assert_eq!(*b, 0));
    while Arc::get_mut(&mut a).is_none() {
        thread::yield_now();
    }
    // Write before join: only get_mut orders this after the thread's read.
    *Arc::get_mut(&mut a).unwrap() = 1;
    handle.join().unwrap();
}
