#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00 — Check statements, compile the solution and inspect three axiom lists.
set -euo pipefail
cd "$(dirname "$(realpath "$0")")/.."
if [[ ${1:-} == --test ]]; then
  test -s RegistryChallenge.lean && test -s RegistrySolution.lean && test -s comparator.json
  exit
fi
if grep -nE '\b(sorry|admit|sorryAx|axiom|native_decide)\b' Vertical.lean Vertical/*.lean Vertical/*/*.lean RegistrySolution.lean; then
  echo "Unexpected proof placeholder or axiom in the solution" >&2
  exit 1
fi
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
lake build RegistrySolution RegistryChallenge
lake env lean PrintAxioms.lean
lake comparator
