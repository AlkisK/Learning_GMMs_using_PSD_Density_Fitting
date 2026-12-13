#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build GMM
lake env lean -j1 -DElab.async=false Audit.lean
