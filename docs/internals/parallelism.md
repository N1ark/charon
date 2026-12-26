# Parallelism in Charon

The way Charon works is currently neatly separated into two phases: first, we create a rustc driver, and [translate] all the information we need into Charon's AST. Next, Charon runs a variety of [transformations] on that output. Both steps are quite parallelisable: items are translated and transformed mostly one at a time. This makes Charon an ideal target for parallelism! We describe here the general way in which this is orchestrated.

To configure parallelism, use the `--threads` flag.

## Translation

Rather than managing threads ourselves, the Charon rustc driver piggybacks on rustc's parallel frontend, reusing the same thread pool rustc uses.

The mechanism is, at a high level, the same as when single-threaded: we have a queue of items to translate, and we process (which may enqueue more items) until the queue is empty. With parallelism, we spawn several worker threads that may all get items from the queue.

The context carried throughout translation is split into crate-wide context, which all threads must share (requiring locks and other synchronisation mechanisms), and item context, which each thread can own. Additionally, the [frontend] also has caches, which are also shared.

This is all pretty ideal so far. Unfortunately, there is one constraint we have to be wary of: because we share threads with rustc, we are at the mercy of rustc's scheduling. rustc is designed in such a way that it expects threads to only be waiting for rustc queries, which can pose problems if we have to wait for locks that belong to Charon:

1. Thread A is computing query Q; at some point it needs to wait for something, so rustc has it run another job, which is a Charon worker under which Q is now paused.
2. The worker tries to take lock L, which a thread B is holding.
3. B, while holding L, queries Q. Q is already in progress on A, so B waits for it.
4. Q can't resume until the Charon worker on A is done, which is waiting for B to release L, which is waiting for Q. We got a deadlock!

The way to avoid this is to simply never hold locks while running rustc queries. This ensures rustc never accidentally schedules a deadlock. The downside of this is that we can't hold locks while computing things with rustc, meaning that we can't guarantee another thread won't also try to compute it. For pure computations, that always get the same result, this means we may sometimes have to run the same computation twice. For side-effectful ones (e.g. registering an item, which allocates ids), we have to be a bit more careful and also double-check that another thread hasn't done part of the work before we perform the side-effectful operation.

Another constraint imposed by parallelism is that the order in which items are translated is no longer deterministic. This means ids of items are no longer stable across runs; we thus need to be careful with tests to properly sort outputs in a stable manner (e.g. using names), to avoid them flaking.

## Transformations

Currently, Charon does not yet exploit the parallelism of transformations to perform them concurrently. We are planning on adding this in the future!

## Performance

Parallelism does not benefit all workflows equally. For now, we only do parallel translation: this means it mainly benefits workflows where many items are translated, and where transformations are a minority of the total time (e.g. the `raw-mir` and `soteria` presets). On real crates, we found that `--threads=4` is the most efficient configuration (this is the default for the flag), with these presets running about 1.6-2x faster in wall-clock time. More threads currently bring diminishing returns, as CPU time grows due to lock contention, without getting significantly faster. We hope to improve this!

Once we have transformation-level parallelism, we expect to see similar improvements on transformation-bound workflows (e.g. the `aeneas` preset).

[translate]: ./charon-translation.md
[transformations]: ./charon-transformations.md
[frontend]: ./frontend.md
