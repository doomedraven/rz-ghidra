#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
# SPDX-License-Identifier: LGPL-3.0-or-later
"""Copy Ghidra's decompile/cpp sources into the build directory and apply patches.

Avoids mutating the upstream Ghidra submodule working tree while guaranteeing
that quoted #include "..." directives in unpatched .cc files resolve patched
.hh headers inside the build directory.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import sys
from pathlib import Path

HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def read_series(patches_dir: Path) -> list[Path]:
    series_file = patches_dir / "series"
    if not series_file.is_file():
        return sorted(patches_dir.glob("*.patch"))
    patches: list[Path] = []
    for raw in series_file.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        p = patches_dir / line
        if not p.is_file():
            raise FileNotFoundError(f"Patch listed in series not found: {p}")
        patches.append(p)
    return patches


def compute_stamp(src_dir: Path, patches: list[Path]) -> str:
    h = hashlib.sha256()
    for path in sorted(src_dir.iterdir()):
        if not path.is_file():
            continue
        st = path.stat()
        h.update(f"S:{path.name}:{st.st_size}:{st.st_mtime_ns}\n".encode("utf-8"))
    for patch in patches:
        h.update(f"P:{patch.name}\n".encode("utf-8"))
        h.update(patch.read_bytes())
    return h.hexdigest()


def parse_unified_diff(patch_text: str) -> list[tuple[str, list[tuple[int, int, int, int, list[str]]]]]:
    """Parse a standard -p1 unified diff into per-file hunk lists."""
    lines = patch_text.splitlines(keepends=True)
    files: list[tuple[str, list[tuple[int, int, int, int, list[str]]]]] = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        if line.startswith("--- ") and i + 1 < n and lines[i + 1].startswith("+++ "):
            old_path = line[4:].strip().split("\t", 1)[0]
            new_path = lines[i + 1][4:].strip().split("\t", 1)[0]
            rel_path = new_path[2:] if new_path.startswith("b/") else new_path
            if rel_path == "/dev/null":
                rel_path = old_path[2:] if old_path.startswith("a/") else old_path
            i += 2
            hunks: list[tuple[int, int, int, int, list[str]]] = []
            while i < n:
                m = HUNK_RE.match(lines[i])
                if not m:
                    break
                old_start = int(m.group(1))
                old_count = int(m.group(2)) if m.group(2) is not None else 1
                new_start = int(m.group(3))
                new_count = int(m.group(4)) if m.group(4) is not None else 1
                i += 1
                hunk_lines: list[str] = []
                o_seen = 0
                n_seen = 0
                while i < n and (o_seen < old_count or n_seen < new_count):
                    hl = lines[i]
                    if hl.startswith("\\ No newline at end of file"):
                        i += 1
                        continue
                    prefix = hl[:1]
                    if prefix == " ":
                        o_seen += 1
                        n_seen += 1
                    elif prefix == "-":
                        o_seen += 1
                    elif prefix == "+":
                        n_seen += 1
                    else:
                        break
                    hunk_lines.append(hl)
                    i += 1
                if o_seen != old_count or n_seen != new_count:
                    raise ValueError(
                        f"Malformed hunk in {rel_path}: expected -{old_count}/+{new_count}, got -{o_seen}/+{n_seen}"
                    )
                hunks.append((old_start, old_count, new_start, new_count, hunk_lines))
            files.append((rel_path, hunks))
        else:
            i += 1
    return files


def apply_patch_file(dst_dir: Path, patch_path: Path) -> None:
    patch_text = patch_path.read_text(encoding="utf-8")
    file_entries = parse_unified_diff(patch_text)
    if not file_entries:
        raise ValueError(f"No hunks found in patch {patch_path.name}")

    for rel_path, hunks in file_entries:
        target = dst_dir / rel_path
        if not target.is_file():
            raise FileNotFoundError(f"{patch_path.name}: target file missing: {target}")
        raw_bytes = target.read_bytes()
        newline = "\r\n" if b"\r\n" in raw_bytes else "\n"
        orig_lines = raw_bytes.decode("utf-8").splitlines()

        out: list[str] = []
        cursor = 0
        for old_start, old_count, _new_start, _new_count, hunk_lines in hunks:
            idx = max(0, old_start - 1)
            if idx < cursor:
                raise ValueError(f"{patch_path.name}: overlapping hunks in {rel_path}")
            out.extend(orig_lines[cursor:idx])
            pos = idx
            for hl in hunk_lines:
                tag = hl[0]
                body = hl[1:].rstrip("\r\n")
                if tag == " ":
                    if pos >= len(orig_lines) or orig_lines[pos] != body:
                        actual = orig_lines[pos] if pos < len(orig_lines) else "<EOF>"
                        raise ValueError(
                            f"{patch_path.name}: context mismatch in {rel_path}:{pos + 1}\n"
                            f"  expected: {body!r}\n"
                            f"  actual:   {actual!r}"
                        )
                    out.append(orig_lines[pos])
                    pos += 1
                elif tag == "-":
                    if pos >= len(orig_lines) or orig_lines[pos] != body:
                        actual = orig_lines[pos] if pos < len(orig_lines) else "<EOF>"
                        raise ValueError(
                            f"{patch_path.name}: deletion mismatch in {rel_path}:{pos + 1}\n"
                            f"  expected: {body!r}\n"
                            f"  actual:   {actual!r}"
                        )
                    pos += 1
                elif tag == "+":
                    out.append(body)
            cursor = pos
        out.extend(orig_lines[cursor:])
        trailing = newline if raw_bytes.endswith((b"\n", b"\r\n")) else ""
        target.write_bytes((newline.join(out) + trailing).encode("utf-8"))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--src", required=True, type=Path)
    parser.add_argument("--dst", required=True, type=Path)
    parser.add_argument("--patches", required=True, type=Path)
    args = parser.parse_args()

    src_dir = args.src.resolve()
    dst_dir = args.dst.resolve()
    patches_dir = args.patches.resolve()

    if not src_dir.is_dir():
        print(f"Error: Ghidra source dir not found: {src_dir}", file=sys.stderr)
        return 1

    patches = read_series(patches_dir)
    stamp = compute_stamp(src_dir, patches)
    stamp_file = dst_dir / ".patch_stamp"
    if stamp_file.is_file() and stamp_file.read_text(encoding="utf-8").strip() == stamp:
        return 0

    if dst_dir.exists():
        shutil.rmtree(dst_dir)
    dst_dir.mkdir(parents=True, exist_ok=True)

    for entry in src_dir.iterdir():
        if entry.is_file():
            shutil.copy2(entry, dst_dir / entry.name)

    for patch_path in patches:
        apply_patch_file(dst_dir, patch_path)

    stamp_file.write_text(stamp + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
