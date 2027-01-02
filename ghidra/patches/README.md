# Downstream Ghidra Patches

`rz-ghidra` tracks official [`NationalSecurityAgency/ghidra`](https://github.com/NationalSecurityAgency/ghidra) release tags directly as the `ghidra/ghidra` submodule and applies a small, version-controlled patch queue from this directory at CMake configure time.

## Why a patch queue instead of a separate fork

Previously, `rz-ghidra` pointed at a separate fork (`rizinorg/ghidra`) carrying 10 commits (`+77/-11` lines across 9 files) on top of upstream Ghidra. That required:

- Rebasing and force-pushing a ~1.2 GB fork repository on every Ghidra release.
- Coordinating changes across two repositories (`rizinorg/ghidra` + `rizinorg/rz-ghidra`) for any decompiler bugfix, with no CI on the fork itself.
- Re-resolving conflicts in `prettyprint.{hh,cc}` and `printc.cc` on every rebase.

By moving fork-only hooks into `rz-ghidra` and keeping the remaining small patches here:

- Upgrading Ghidra or applying an urgent decompiler fix is a **single PR in `rz-ghidra`**, verified by full Linux/Windows CI.
- Builds remain **100% offline-compatible** for distribution packagers (git submodules and release source tarballs, no build-time downloads).
- The `ghidra/ghidra` submodule working tree is **never modified**.

## How build-time patching works

1. During CMake configure, `ghidra/CMakeLists.txt` runs `ghidra/apply_patches.py` (falling back to GNU/BSD `patch -p1` if Python 3 is unavailable).
2. `ghidra/Ghidra/Features/Decompiler/src/decompile/cpp` (~7 MB) is copied into `${CMAKE_CURRENT_BINARY_DIR}/cpp` and the patches listed in `series` are applied there.
   - Copying the full `cpp/` directory (rather than overlaying only patched headers via `-I`) ensures that quoted `#include "..."` directives in unpatched `.cc` files resolve patched `.hh` headers in the same directory.
3. A SHA-256 stamp (`${CMAKE_CURRENT_BINARY_DIR}/cpp/.patch_stamp`) skips re-copying when neither upstream sources nor patches changed, avoiding unnecessary rebuilds.
4. `series` and `*.patch` are registered in `CMAKE_CONFIGURE_DEPENDS`, so editing any patch triggers automatic re-patching on the next build.

## Active patch series

Patches are applied in the exact order listed in `series`:

| Patch | Files | Purpose | Upstream Status | Drop When |
|---|---|---|---|---|
| `0001-rangemap-insert-erase.patch` | `rangemap.hh` | Fix duplicate sub-range insertion in `rangemap::insert()` and incomplete `rightsew` boundary scan in `rangemap::erase()` that caused infinite `ActionRestartGroup` loops. | [NationalSecurityAgency/ghidra#10456](https://github.com/NationalSecurityAgency/ghidra/pull/10456) | Merged into pinned Ghidra release |
| `0002-printc-emitlabel-invalid-addr.patch` | `printc.cc` | Guard `PrintC::emitLabel()` against `addr.isInvalid()` to prevent null `AddrSpace` dereference in `addr.getShortcut()`. | [NationalSecurityAgency/ghidra#10457](https://github.com/NationalSecurityAgency/ghidra/pull/10457) | Merged into pinned Ghidra release |
| `0003-printc-newline-before-else.patch` | `printc.hh`, `printc.cc` | Add `PrintC::setNewlineBeforeElse()` for the `ghidra.nl.else` config variable without duplicating `PrintC::emitBlockIf()`. | Downstream-only (candidate to upstream) | Upstream adds equivalent formatting option |
| `0004-typefactory-protected-setfields.patch` | `type.hh` | Move `TypeFactory::setFields()` from `private` to `protected` so `RizinTypeFactory` can populate `TypeStruct` fields (including `TypeCode` function-pointer members). | Downstream-only (candidate to upstream) | Upstream exposes `setFields()` as `protected`/`public` |
| `0005-sleigh-arch-shutdown-clear-descriptions.patch` | `sleigh_arch.cc` | Uncomment `description.clear()` in `SleighArchitecture::shutdown()` so changing `ghidra.sleighhome` at runtime re-scans SLEIGH specs. | Downstream-only | Upstream provides a public reset/clear method for `description` |
| `0006-parsercontext-protected-getbasestate.patch` | `context.hh` | Expose `protected: ConstructState **getBaseState()` for `SleighParserContext` (`BUILD_SLEIGH_PLUGIN=ON`). | Downstream-only | Upstream exposes a protected accessor or `SleighInstruction` stops binding `base_state` |
| `0007-slghscan-stoull-windows.patch` | `slghscan.l`, `slghscan.cc` | Use `std::stoull()` instead of `std::stoul()` in `scan_number()` so 64-bit SLEIGH constants (e.g. `68000.sinc:2639`) do not overflow on 64-bit Windows (LLP64). | [NationalSecurityAgency/ghidra#10458](https://github.com/NationalSecurityAgency/ghidra/pull/10458) | Merged into pinned Ghidra release |
| `0008-architecture-check-interrupt.patch` | `architecture.hh`, `action.cc`, `flow.cc` | Add virtual `Architecture::checkInterrupt()` checked in `Action::perform()`, `ActionPool::apply()`, and `FlowInfo::fallthru()`/`generateOps()` so `cmd.timeout` and `SIGINT` cooperatively abort decompilation via `LowlevelError`. | Downstream-only (candidate to upstream) | Upstream adds cooperative cancellation hook |
| `0009-preserve-multiequal-block-order.patch` | `coreaction.cc`, `funcdata_block.cc` | Reinsert `CPUI_MULTIEQUAL` ops converted in-place by `ActionStackPtrFlow::analyzeExtraPop()` and `ActionMultiCse::apply()` after remaining `CPUI_MULTIEQUAL` ops, and scan past non-`MULTIEQUAL` ops in `Funcdata::branchRemoveInternal()` to prevent `Splicing block with MULTIEQUAL` errors and `Merge::trimOpInput()` OOB crashes. | Candidate to upstream | Merged into pinned Ghidra release |

## Legacy fork commits removed

The following commits from the former `rizinorg/ghidra` fork are no longer needed as patches because `rz-ghidra` now uses upstream public/protected/virtual APIs directly:

- `ca4ca0d493` (`virtual PrintC::emitStatement`/`emitGotoStatement`): unused in `RizinPrintC`.
- `7b415f009c` (force `XmlEncode` in `EmitMarkup::setOutputStream`): replaced by `arch.print->setPackedOutput(false)` in `src/core_ghidra.cpp`.
- `5fec0b30c3` (`collectSpecFiles`/`getLanguageDescriptions`): replaced by `using ghidra::SleighArchitecture::collectSpecFiles` in `src/RizinArchitecture.h` and upstream `SleighArchitecture::getDescriptions()`.
- `a2087bc71b` (`Emit::tagNoReturn` across `prettyprint.{hh,cc}` and `printc.cc`): replaced by overriding `virtual PrintC::emitFunctionDeclaration()` in `src/RizinPrintC.cpp`.
- `6fe6293b0c` (`Sleigh::getContextCache()`): replaced by a `ghidra::ContextCache` member owned by `RizinSleigh` in `src/SleighInstruction.h`.
- Comma spacing portion of `3e5d774389` (`option_space_after_comma` and `PrintC::comma`): moved into `RizinPrintC`.

## Upgrading to a new Ghidra release

1. Advance the `ghidra/ghidra` submodule to the target official tag:
   ```sh
   git -C ghidra/ghidra fetch origin tag Ghidra_12.X_build
   git -C ghidra/ghidra checkout Ghidra_12.X_build
   ```
2. Check each patch in `ghidra/patches/series`:
   - Delete any patch whose upstream PR is already included in the new tag (and remove it from `series` and this `README.md`).
   - Refresh any remaining patch with shifted context lines by generating a `-p1` diff relative to `Ghidra/Features/Decompiler/src/decompile/cpp`:
     ```sh
     git -C ghidra/ghidra diff --relative=Ghidra/Features/Decompiler/src/decompile/cpp > ghidra/patches/000X-name.patch
     git -C ghidra/ghidra checkout -- .
     ```
3. Compare `Ghidra/Features/Decompiler/src/decompile/cpp/Makefile` (`CORE`, `DECCORE`, `SLEIGH`, `GHIDRA`) against `ghidra/CMakeLists.txt` and add/remove any new `.cc` files.
4. Build all targets (including optional executables and parser generation) and run the test suite:
   ```sh
   cmake -B build -GNinja -DBUILD_SLEIGH_PLUGIN=ON -DBUILD_DECOMPILE_EXECUTABLE=ON -DBUILD_DECOMPILE_CLI_EXECUTABLE=ON
   ninja -C build install
   cd test && rz-test -L db/extras/ghidra db/extras/asm_ghidra db/extras/analysis_ghidra
   ```
5. Update `src/*.cpp` for any upstream C++ API changes and review any decompiler output diffs in `test/db/extras/ghidra`.
