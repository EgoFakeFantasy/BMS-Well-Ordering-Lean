#!/usr/bin/env bash
# BMS-Well-Ordering-Lean 修改：扩展上游检查，串行验证桥接工程与最终定理公理。
# 串行检查根工程、扫描工具、BMS 桥接工程及最终定理公理依赖。需要 Bash 4 或以上。
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
shopt -s globstar nullglob
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

export REPLAY_THREADS="${REPLAY_THREADS:-1}"
readonly lean_batch_size=64
case "${1:-all}" in
  all|root|bridge) ;;
  *) printf 'Usage: %s [all|root|bridge]\n' "$0" >&2; exit 2 ;;
esac

if [[ ${1:-all} != bridge ]]; then
  lean_targets=(YesMetaZFC)
  for lean_source in YesMetaZFC/**/*.lean; do
    lean_module="${lean_source%.lean}"
    lean_targets+=("${lean_module//\//.}")
  done

  printf '检查 %s 个 Lean 模块及 prove_auto_sweep 工具\n' "${#lean_targets[@]}"
  for ((offset = 0; offset < ${#lean_targets[@]}; offset += lean_batch_size)); do
    lean_batch=("${lean_targets[@]:offset:lean_batch_size}")
    lake --wfail build "${lean_batch[@]}"
  done
  lake --wfail build prove_auto_sweep
  python3 scripts/replay.py YesMetaZFC
fi
if [[ ${1:-all} == root ]]; then exit 0; fi

python3 scripts/prepare-bridge.py
printf '检查 BMS 可构造模型桥接及最终定理公理依赖\n'
(
  cd ConstructibleBridge
  lake build BMSConstructibleBridge
  lake build BMSTools
  bridge_targets=()
  for lean_source in BMSConstructibleBridge/**/*.lean BMSTools/**/*.lean; do
    lean_module="${lean_source%.lean}"
    bridge_targets+=("${lean_module//\//.}")
  done
  for ((offset = 0; offset < ${#bridge_targets[@]}; offset += lean_batch_size)); do
    bridge_log="$(mktemp)"
    lake build "${bridge_targets[@]:offset:lean_batch_size}" 2>&1 | tee "$bridge_log"
    if grep -Eq 'declaration uses .sorry.|sorryAx' "$bridge_log"; then
      printf '桥接模块仍含未完成的 Lean 证明。\n' >&2
      exit 1
    fi
  done
  lake env lean --trust=0 BMSTools/Audit.lean
  lake env lean --trust=0 BMSConstructibleBridge/AxiomAudit.lean
  lake env lean --trust=0 BMSConstructibleBridge/SecondOrderHereditaryBMSAxiomAudit.lean
  lake env lean --trust=0 BMSConstructibleBridge/SecondOrderCoreAxiomAudit.lean
  lake env lean --trust=0 BMSConstructibleBridge/FiniteBoundaryAudit.lean
  lake env lean --trust=0 BMSConstructibleBridge/SecondOrderAudit.lean
  lake env lean --trust=0 BMSConstructibleBridge/ThirdOrderAudit.lean
  python3 ../scripts/replay.py BMSConstructibleBridge BMSTools
)
