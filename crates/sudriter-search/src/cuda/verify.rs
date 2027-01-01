//! One verifier per search. CUDA owns the launch stream. The verifier
//! receives owned host words only and cannot outlive this generation.
use anyhow::{Result, bail};
use std::sync::mpsc::{self, Receiver, SyncSender, TryRecvError};

pub(super) struct Queue<T> {
    pending: SyncSender<Vec<T>>,
    checked: Receiver<Result<Vec<T>>>,
    shortest: usize,
}

impl<T> Queue<T> {
    pub fn submit(&mut self, model: Vec<T>) -> Result<()> {
        // Only strict improvements need an entry-wise parent check. A
        // repeated device minimum remains resident for the next launch.
        if model.len() < self.shortest {
            self.shortest = model.len();
            if self.pending.send(model).is_err() {
                bail!("CUDA verifier stopped before checking a candidate");
            }
        }
        Ok(())
    }

    pub fn collect(&mut self, best: &mut Vec<T>) -> Result<()> {
        loop {
            let model = match self.checked.try_recv() {
                Ok(result) => result?,
                Err(TryRecvError::Empty) => return Ok(()),
                Err(TryRecvError::Disconnected) => bail!("CUDA verifier disconnected"),
            };
            if model.len() < best.len() {
                *best = model;
            }
        }
    }
}

pub(super) fn run<T: Send>(
    mut best: Vec<T>,
    check: impl Fn(&[T]) -> Result<()> + Send,
    drive: impl FnOnce(&mut Vec<T>, &mut Queue<T>) -> Result<()>,
) -> Result<Vec<T>> {
    std::thread::scope(|scope| {
        // Bound memory even for large coordinate words. The return channel
        // cannot block the worker while the driver is submitting an update.
        let (pending, candidates) = mpsc::sync_channel::<Vec<T>>(4);
        let (completed, checked) = mpsc::channel();
        scope.spawn(move || {
            for model in candidates {
                let result = check(&model).map(|()| model);
                if completed.send(result).is_err() {
                    break;
                }
            }
        });
        let mut queue = Queue {
            pending,
            checked,
            shortest: best.len(),
        };
        drive(&mut best, &mut queue)?;
        // A winning model can arrive during the last launch. Drain before
        // the caller decides between SAT, timeout and interruption.
        drop(queue.pending);
        for result in queue.checked {
            let model = result?;
            if model.len() < best.len() {
                best = model;
            }
        }
        Ok(best)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        sync::atomic::{AtomicUsize, Ordering},
        thread,
    };

    #[test]
    fn checks_strict_improvements_off_driver_and_drains_last_hit() -> Result<()> {
        let driver = thread::current().id();
        let calls = AtomicUsize::new(0);
        let model = run(
            vec![1; 4],
            |_| {
                assert_ne!(thread::current().id(), driver);
                calls.fetch_add(1, Ordering::Relaxed);
                Ok(())
            },
            |_, queue| {
                queue.submit(vec![2; 3])?;
                queue.submit(vec![3; 3])?;
                queue.submit(vec![4; 2])
            },
        )?;
        assert_eq!(calls.load(Ordering::Relaxed), 2);
        assert_eq!(model, [4, 4]);
        Ok(())
    }

    #[test]
    fn invalid_final_candidate_cannot_be_published() {
        let result = run(
            vec![0; 3],
            |_| bail!("invalid model"),
            |_, queue| queue.submit(vec![1; 2]),
        );
        assert_eq!(result.unwrap_err().to_string(), "invalid model");
    }
}
