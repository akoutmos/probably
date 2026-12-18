# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

The first release.

### Added

- Nine sketches: `Probably.HLL` (HyperLogLog), `Probably.Bloom`, `Probably.BinaryFuse`, `Probably.CountMin`,
  `Probably.MinHash`, `Probably.MisraGries`, `Probably.KLL`, `Probably.Reservoir` and `Probably.IBLT`. All but the
  binary fuse filter can be merged.
- `Probably.Codec`: a versioned binary format with a checksum, for storing and sending sketches.
- An Ecto type for each sketch, such as `Probably.HLL.Ecto`, and `Probably.Ecto.merge/5` to add to a stored sketch
  without losing concurrent updates. Ecto is optional. PostgreSQL is the only supported database.
- Laws about every sketch and the binary format, proven for all inputs with [Lynx](https://github.com/josevalim/lynx)
  and Lean. The [guide](guides/proofs.md) lists what is proven and what is only tested.
