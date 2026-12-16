# lean-zip-common

Shared utilities for [lean-zip](https://github.com/kim-em/lean-zip) and
[lean-zstd](https://github.com/kim-em/lean-zstd).

## Contents

- **ZipForStd/** — Lemmas about `Array`, `ByteArray`, `List`, and `Nat` that are
  missing from Lean's standard library. Candidates for upstreaming.
- **ZipCommon.Binary** — Little-endian and octal ASCII binary encoding/decoding.
- **ZipCommon.Handle** — File handle shims (seek, fileSize, symlink) via C FFI.
- **ZipCommon.Spec.BinaryCorrect** — Roundtrip correctness proofs for binary encoding.

## Usage

Add to your `lakefile.lean`:

```lean
require zipCommon from git
  "https://github.com/kim-em/lean-zip-common" @ "main"
```

## Build

```
lake build
```

## Lean toolchain

This repository tracks every Lean release candidate and stable release; the current
version is in [`lean-toolchain`](lean-toolchain). It is kept current by an AI agent, see
[kim-em/toolchain-bumps](https://github.com/kim-em/toolchain-bumps).

## License

Apache-2.0
