#!/usr/bin/env bash
# Checks that the definitions and the three theorem statements in
#   formal_conjectures_draft/GreenSpectralRadius.lean   (statement file for google-deepmind/formal-conjectures)
# are character-identical to those proved in
#   lean/KnillCounterexample/FormalConjectures.lean     (kernel-checked in this repository).
set -euo pipefail
cd "$(dirname "$0")/.."
draft=formal_conjectures_draft/GreenSpectralRadius.lean
proof=lean/KnillCounterexample/FormalConjectures.lean

defs_draft=$(awk '/^namespace Knill.GreenSpectralRadius/{f=1} f&&/^set_option linter.style.formal_proof_palomar/{exit} f' "$draft")
defs_proof=$(awk '/^namespace Knill.GreenSpectralRadius/{f=1} f&&/^end Knill.GreenSpectralRadius/{exit} f' "$proof")
if [ "$defs_draft" != "$defs_proof" ]; then
  echo "MISMATCH: definitions differ between $draft and $proof"; exit 1
fi

for t in questionB_spectralRadius questionB_spectralRadius_flag green_power_positive; do
  a=$(awk "/^theorem $t :/{f=1} f{print} f&&/:= by/{exit}" "$draft")
  b=$(awk "/^theorem $t :/{f=1} f{print} f&&/:= by/{exit}" "$proof")
  if [ -z "$a" ] || [ "$a" != "$b" ]; then
    echo "MISMATCH: statement of $t differs"; exit 1
  fi
done
echo "OK: definitions and all three statements are identical in draft and proof."
