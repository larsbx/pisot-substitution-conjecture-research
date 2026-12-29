# Lean archive-root mechanism control (2026-12-13)

Toolchain: Lean 4.34.0-rc2, from the native package working directory.
The unrooted invocation of the exact pinned `RenewalReflection.lean`
reproduced the upstream error: input file must be contained in root
directory. The source had been recovered by `git show` from
`739ac6fdefaed41c42ed435ae86f10ea9f691a39`.

A separate minimal mechanism control used two external directories
(recovered sources and archive sources) with these contents:

- `RootTest.lean`: `def rootTestValue : Nat := 42`
- `RootProof.lean`: `import RootTest` followed by
  `theorem rootTestWitness : rootTestValue = 42 := rfl`
- `RootRun.lean`: `import RootProof` followed by
  `def main : IO Unit := IO.println rootTestValue`

From the native package working directory, the unrooted first invocation
was refused. With `LEAN_PATH` set to the recovered directory and explicit
roots, the following commands succeeded:

```bash
lean --root="$recovered" -j1 -DautoImplicit=false -o "$recovered/RootTest.olean" "$recovered/RootTest.lean"
lean --root="$archive" -j1 -DautoImplicit=false -o "$recovered/RootProof.olean" "$archive/RootProof.lean"
test "$(lean --root="$archive" -j1 -DautoImplicit=false --run "$archive/RootRun.lean")" = 42
```

This is a local invocation/import/entry-point control, not a fresh native
build or an additional mathematical certificate receipt. The full
exact-head hosted replay is still required. The archived theorem sources,
pinned upstream source bytes, fixtures, and fifteen receipt checks are
unchanged.

Additionally, the exact pinned `RenewalReflection.lean` was re-elaborated
from the native package working directory using the proposed explicit
recovered-source root, against previously built local native dependencies.
It successfully emitted the `RenewalReflection.olean` and named recursive
axiom receipts; see `local-root-replay/RenewalReflection.log`. The unrooted
refusal is retained alongside it. This is not #721's exact-head hosted
acceptance or the complete #728 fresh native replay.
