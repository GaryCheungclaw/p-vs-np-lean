#!/bin/bash
# audit_all.sh — 全库完整性审计（逐文件 `lake env lean`），归因 + hub 排行
#
# 用法:
#   bash scripts/audit_all.sh              # 全新跑一遍（默认输出 /tmp/pnp3/audit_v2）
#   bash scripts/audit_all.sh --list       # 只打印文件数/跳过数
#   bash scripts/audit_all.sh --resume     # 续跑（用已有 done 清单）
#   PAR=2 TMO=120 OUTDIR=/tmp/pnp3/audit_v2 bash scripts/audit_all.sh
#
# 产物:
#   $OUTDIR/results.tsv     file rc nerr timeout maxrss_mb ndep nown first_own_error deps
#   $OUTDIR/done.txt        已审计文件（续跑用）
#   $OUTDIR/skip.txt        人工跳过（内存炸弹）
#   $OUTDIR/logs/           每个文件的完整 lean 输出
#   $OUTDIR/AUDIT_V2.md     人读报告
#
# 硬约束（Gary 2026-12-04 指示，生死线）:
#   - 并行 P=2（8 路撑爆 16GB 交换区）
#   - 单文件硬超时 120s；超时 killpg 连带杀 lake + lean 子进程
#   - 永久跳过 PvsNP/ReadsWithinTheorem.lean（单文件 9.9GB 内存炸弹）
#   - 不修改任何 .lean 源文件，不跑 lake build
#   - 只读 .lean 源 + 复用现成 .lake olean
#
# 归因口径（三项分开计数，不许合并）:
#   pass     rc=0
#   timeout  120s 被杀
#   blocked  有 `object file ... does not exist` 错误 → 依赖 olean 缺失，根本没有真正编译
#   self     没有 olean 缺失错误、但 rc≠0 → 真实的自身编译错误
#   mixed    既有 olean 缺失、又有其它错误（其它错误可能是级联，单列不并入 self）

set -u
cd "$(dirname "$0")/.." || exit 1
REPO=$(pwd)

export PATH="$HOME/.elan/bin:$PATH"

OUTDIR=${OUTDIR:-/tmp/pnp3/audit_v2}
LOGS=$OUTDIR/logs
DONE=$OUTDIR/done.txt
SKIPF=$OUTDIR/skip.txt
RESULTS=$OUTDIR/results.tsv
REPORT=$OUTDIR/AUDIT_V2.md
PAR=${PAR:-2}
TMO=${TMO:-120}

mkdir -p "$OUTDIR" "$LOGS"
: > "$SKIPF"
# 内存炸弹清单（永久跳过，永不重跑）
printf 'PvsNP/ReadsWithinTheorem.lean\t内存炸弹：单文件峰值 9.9GB，打爆交换区（2026-12-04 确认）\n' >> "$SKIPF"

build_list() {
  ls PvsNP/*.lean 2>/dev/null
  ls *.lean 2>/dev/null
}
if [ -n "${ONLY:-}" ]; then
  # 只审指定文件（空格分隔），用于冒烟/复检；TOTAL 仍按全库算
  build_list | sort -u > "$OUTDIR/_all_files.txt"
  : > "$OUTDIR/_only.txt"
  for f in $ONLY; do echo "$f" >> "$OUTDIR/_only.txt"; done
else
  build_list | sort -u > "$OUTDIR/_all_files.txt"
fi
TOTAL=$(wc -l < "$OUTDIR/_all_files.txt" | tr -d ' ')
NSKIP=$(wc -l < "$SKIPF" | tr -d ' ')

if [ "${1:-}" = "--list" ]; then
  echo "total .lean files: $TOTAL"
  echo "skip: $NSKIP ($(cut -f1 "$SKIPF" | tr '\n' ' '))"
  [ -f "$DONE" ] && echo "already done: $(wc -l < "$DONE")"
  exit 0
fi

# ---------- heavy lock ----------
LOCK=/tmp/pnpverify/heavy.lock.d
acquire_lock() {
  mkdir -p /tmp/pnpverify
  local waited=0
  while ! mkdir "$LOCK" 2>/dev/null; do
    local owner=""
    [ -f "$LOCK/owner" ] && owner=$(cut -d' ' -f1 "$LOCK/owner" 2>/dev/null)
    if [ -n "$owner" ] && ! kill -0 "$owner" 2>/dev/null; then
      local stale="$LOCK.stale.A4reaudit-$$"
      if mv "$LOCK" "$stale" 2>/dev/null; then
        echo "[lock] 接管死锁 $LOCK (owner $owner 已死) → $stale"
        continue
      fi
    fi
    if [ "$waited" -ge 1800 ]; then
      echo "[lock] 等 $LOCK 超过 30 分钟，放弃" >&2
      exit 3
    fi
    [ $((waited % 30)) -eq 0 ] && echo "[lock] $LOCK 被占 (owner=${owner:-?})，等… (${waited}s)"
    sleep 5
    waited=$((waited + 5))
  done
  echo "$$ A4-reaudit $(date +%s)" > "$LOCK/owner"
  echo "[lock] 拿到 $LOCK (pid $$)"
}
release_lock() {
  [ -d "$LOCK" ] && rm -f "$LOCK/owner" && rmdir "$LOCK" 2>/dev/null && echo "[lock] 释放 $LOCK"
}
trap release_lock EXIT INT TERM

# ---------- 单文件审计 worker ----------
audit_one() {
  f="$1"
  key=$(echo "$f" | tr '/' '_')
  log="$LOGS/${key}.log"

  python3 - "$f" "$log" "$TMO" "$REPO" <<'PY'
import subprocess, sys, os, signal, resource, re, json

f, log, tmo, repo = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
rc, timed = 0, 0
maxrss_mb = 0
try:
    with open(log, "w") as fh:
        proc = subprocess.Popen(["lake", "env", "lean", f], cwd=repo,
                                stdout=fh, stderr=subprocess.STDOUT,
                                start_new_session=True)   # 独立进程组
        try:
            rc = proc.wait(timeout=tmo)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(os.getpgid(proc.pid), signal.SIGKILL)  # 连带杀 lake+lean
            except ProcessLookupError:
                pass
            proc.wait()
            rc, timed = 124, 1
        ru = resource.getrusage(resource.RUSAGE_CHILDREN)
        maxrss_mb = int(ru.ru_maxrss / (1024 * 1024))  # macOS: bytes
except Exception as e:
    rc, timed = 125, 0
    with open(log, "a") as fh:
        fh.write("WRAPPER ERROR: %r\n" % (e,))

txt = open(log, errors="replace").read()
lines = [l.rstrip() for l in txt.splitlines() if l.strip()]

# 依赖 olean 缺失错误
DEP_RE = re.compile(r"error: object file '([^']+)' of module ([\w.]+) does not exist")
deps, dep_mods = 0, []
for l in lines:
    m = DEP_RE.search(l)
    if m:
        deps += 1
        dep_mods.append(m.group(2))

def is_err(l):
    return (": error" in l) or l.startswith("error:")
errs = [l for l in lines if is_err(l)]
own = [l for l in errs if not DEP_RE.search(l)]
first_own = own[0].replace("\t", " ")[:300] if own else ""
first_any = (errs[0] if errs else (lines[0] if lines else "")).replace("\t", " ")[:300]
if not first_own:
    first_own = first_any

deps_s = ",".join(sorted(set(dep_mods)))
print("%s\t%d\t%d\t%d\t%d\t%d\t%d\t%s\t%s" % (
    f, rc, len(errs), timed, maxrss_mb, deps, len(own), first_own, deps_s))
PY
}

export -f audit_one
export LOGS TMO REPO

# ---------- 报告生成 ----------
gen_report() {
  python3 - "$RESULTS" "$REPORT" "$OUTDIR/_all_files.txt" "$DONE" "$SKIPF" "$TOTAL" "$REPO" <<'PY'
import sys, os, time, re, subprocess
from collections import Counter, defaultdict

res, rep, allf, donef, skipf, total, repo = sys.argv[1:8]
total = int(total)

skips = {}
for line in open(skipf, errors="replace"):
    p = line.rstrip("\n").split("\t")
    if p and p[0]:
        skips[p[0]] = p[1] if len(p) > 1 else "跳过"

seen, rows = set(), []
for line in open(res, errors="replace"):
    p = line.rstrip("\n").split("\t")
    if len(p) < 9 or p[0] in seen:
        continue
    seen.add(p[0]); rows.append(p)

def cls(r):
    rc, timed, ndep, nown = r[1], r[3], r[5], r[6]
    if rc == "0":
        return "pass"
    if timed == "1":
        return "timeout"
    if ndep != "0" and nown == "0":
        return "blocked"
    if ndep != "0" and nown != "0":
        return "mixed"
    return "self"

buckets = defaultdict(list)
for r in rows:
    buckets[cls(r)].append(r)

# module -> source path, for the missing-olean attribution
oleans = set()
for root, dirs, files in os.walk(os.path.join(repo, ".lake/build/lib/lean")):
    for fn in files:
        if fn.endswith(".olean"):
            rel = os.path.relpath(os.path.join(root, fn), os.path.join(repo, ".lake/build/lib/lean"))
            oleans.add(rel[:-6].replace("/", "."))

rc_of = {r[0]: r[1] for r in rows}
def module_src(m):
    rel = m.replace(".", "/") + ".lean"
    return rel

# 依赖缺 olean 的模块 → 被谁挡住
blocker = defaultdict(list)   # module -> [files]
for r in rows:
    if r[8]:
        for m in r[8].split(","):
            if m:
                blocker[m].append(r[0])

# 直接 import 图（失败文件）
def imports_of(path):
    try:
        txt = open(path, errors="replace").read(200000)
    except OSError:
        return []
    out = []
    for l in txt.splitlines():
        m = re.match(r"^\s*import\s+([\w.]+)", l)
        if m:
            out.append(m.group(1))
    return out

fail_files = [r[0] for r in buckets["self"] + buckets["mixed"] + buckets["blocked"] + buckets["timeout"]]
hub = Counter()
for f in fail_files:
    for m in set(imports_of(f)):
        hub[m] += 1

head = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=repo,
                      capture_output=True, text=True).stdout.strip()
dirty = subprocess.run(["git", "status", "--porcelain"], cwd=repo,
                       capture_output=True, text=True).stdout.count("\n")

L = []
L.append("# 全库完整性审计 v2 — 编译失败清单\n")
L.append("**生成时间**：%s  |  **commit**：`%s`（工作树 %d 项未提交）" % (
    time.strftime("%Y-%m-%d %H:%M:%S"), head, dirty))
L.append("\n**脚本**：`scripts/audit_all.sh`（可复用；本报告由它生成）\n")
L.append("---\n")
L.append("## 一、口径\n")
L.append("- 每个 `.lean` 单独 `lake env lean <file>`，2 路并行，单文件硬超时 120s，超时 `killpg` 连带杀 `lake`+`lean`")
L.append("- 复用现成 `.lake` olean，**不跑 `lake build`**；不修改任何 `.lean` 源文件")
L.append("- **永久跳过**：`PvsNP/ReadsWithinTheorem.lean`（单文件峰值 9.9GB，内存炸弹）")
L.append("- 归因**三项分开计数**：`blocked`（只报 olean 缺失，根本没真正编译）/ `self`（无 olean 缺失、真实自身错误）/ `mixed`（两者都有）\n")
L.append("## 二、总数\n")
L.append("| 指标 | 数量 |")
L.append("|---|---|")
L.append("| 清单总文件数 | %d |" % total)
L.append("| 已审计 | %d |" % len(seen))
L.append("| **通过 (rc=0)** | **%d** |" % len(buckets["pass"]))
L.append("| **失败 (rc≠0)** | **%d** |" % (len(rows) - len(buckets["pass"])))
L.append("| ├ 自身报错 `self` | **%d** |" % len(buckets["self"]))
L.append("| ├ 被依赖 olean 遮挡 `blocked` | %d |" % len(buckets["blocked"]))
L.append("| ├ 混合 `mixed` | %d |" % len(buckets["mixed"]))
L.append("| └ 超时 (120s) | %d |" % len(buckets["timeout"]))
L.append("| 人工跳过 | %d |" % len(skips))
L.append("| 未审 | %d |" % (total - len(seen) - len(skips)))
L.append("")

bomb = [(r[0], int(r[4])) for r in rows if r[4].isdigit() and int(r[4]) > 3000]
bomb.sort(key=lambda x: -x[1])
if bomb:
    L.append("## 三、⚠️ 内存炸弹（峰值 RSS > 3GB）\n")
    L.append("| 文件 | 峰值 RSS |")
    L.append("|---|---|")
    for f, mb in bomb:
        L.append("| `%s` | %.1f GB |" % (f, mb / 1024))
    L.append("")

L.append("## 四、hub 排行（失败文件最常 import 的模块 = 下一个堵塞点）\n")
if hub:
    L.append("| # | 模块 | 被多少失败文件 import | 该模块自身状态 |")
    L.append("|---|---|---|---|")
    for i, (m, c) in enumerate(hub.most_common(15), 1):
        src = module_src(m)
        st = ("✅ pass" if rc_of.get(src) == "0"
              else ("❌ %s" % rc_of.get(src) if src in rc_of else ("oleans 有" if m in oleans else "源不在清单/无 olean")))
        L.append("| %d | `%s` | %d | %s |" % (i, m, c, st))
    L.append("")
else:
    L.append("_无失败文件_\n")

L.append("## 五、olean 缺失的堵塞源（谁把别人挡住）\n")
if blocker:
    L.append("| 缺失模块 | 源码状态 | 被挡文件数 |")
    L.append("|---|---|---|")
    items = sorted(blocker.items(), key=lambda kv: -len(kv[1]))
    for m, fs in items[:20]:
        src = module_src(m)
        st = ("✅ 源文件自身 pass（只是没构建）" if rc_of.get(src) == "0"
              else ("❌ 源文件自身失败" if src in rc_of else "源文件不在清单"))
        L.append("| `%s` | %s | %d |" % (m, st, len(fs)))
    L.append("")
else:
    L.append("_无 olean 缺失_\n")

def table(title, rs, note=""):
    if not rs:
        return
    L.append("## %s\n" % title)
    if note:
        L.append(note + "\n")
    L.append("| 文件 | error 数 | 峰值MB | 第一条错误 |")
    L.append("|---|---|---|---|")
    for r in sorted(rs, key=lambda r: (-int(r[2]), r[0])):
        e = r[7].replace("|", "\\|")[:220]
        L.append("| `%s` | %s | %s | %s |" % (r[0], r[2], r[4], e))
    L.append("")

table("六、自身报错（self）", buckets["self"],
      "无任何 olean 缺失错误 → 这些是**真实**的编译错误。")
table("七、混合（mixed）", buckets["mixed"],
      "既有 olean 缺失、又有其它错误；其它错误可能是级联，**不计入 self**。")
table("八、被依赖遮挡（blocked）", buckets["blocked"],
      "只报 `object file ... does not exist`；依赖修好后才会暴露真实状态。")
table("九、超时", buckets["timeout"], "120s 硬超时，`killpg` 已连带清理子进程。")

open(rep, "w").write("\n".join(L) + "\n")
PY
}

# ---------- 主循环 ----------
if [ "${1:-}" != "--resume" ]; then
  : > "$RESULTS"; : > "$DONE"
fi
touch "$DONE"
cut -f1 "$SKIPF" | sed '/^$/d' >> "$DONE"
sort -u "$DONE" -o "$DONE"

: > "$OUTDIR/_pending.txt"
SRC_LIST="$OUTDIR/_all_files.txt"
[ -f "$OUTDIR/_only.txt" ] && SRC_LIST="$OUTDIR/_only.txt"
while IFS= read -r f; do
  grep -qxF "$f" "$DONE" || echo "$f" >> "$OUTDIR/_pending.txt"
done < "$SRC_LIST"
NPEND=$(wc -l < "$OUTDIR/_pending.txt" | tr -d ' ')

echo "== 审计开始: 总 $TOTAL / 待审 $NPEND / 跳过 $NSKIP / 并行 $PAR / 超时 ${TMO}s =="
echo "== 输出: $OUTDIR =="

acquire_lock

# par 执行（不分批，直接 xargs -P 控并发；结果行原子追加）
# shellcheck disable=SC2016
xargs -P "$PAR" -I{} bash -c 'audit_one "$@"' _ {} < "$OUTDIR/_pending.txt" >> "$RESULTS"
cat "$OUTDIR/_pending.txt" >> "$DONE"
sort -u "$DONE" -o "$DONE"

gen_report
echo "== 完成 =="
sed -n '/## 二、总数/,/^$/p' "$REPORT"
