#!/usr/bin/env bash
# tools/axiom_sweep.sh — 全库公理体检（一条命令复跑）
#
# 对 `verify_all.sh` 清单里的每个文件，用 `#print axioms` 抓**该文件声明的全部常量**
# （定理/引理/定义/实例，名字直接取自 .lake 的 .ilean，不靠 grep 猜）的公理依赖，
# 分三类报告：
#   ① 完全干净：只有 propext / Classical.choice / Quot.sound（Lean 标准三件套）
#   ② native 依赖：出现 native_decide 生成的私有公理（ax_* / Lean.ofReduceBool / trustCompiler）
#   ③ 不干净：出现 sorryAx 或自定义 axiom 声明
#
# 用法：
#   bash tools/axiom_sweep.sh                # 默认 BATCH=20，单批超时 900s
#   BATCH=8 LIMIT=1800 bash tools/axiom_sweep.sh
#   OUT=/tmp/mysweep bash tools/axiom_sweep.sh
#
# 产物（默认写到 out/axiom_sweep_<时间戳>/）：
#   files.txt        清单（按 verify_all.sh 顺序）
#   declmap.tsv      decl <TAB> module      每个常量的归属文件
#   raw/batch_N.log  每批 `#print axioms` 原始输出
#   summary.tsv      module <TAB> decls <TAB> clean <TAB> native <TAB> sorry <TAB> custom
#   dirty.tsv        module <TAB> decl <TAB> class <TAB> axioms
#   source_hints.tsv module <TAB> sorry? <TAB> native_decide? <TAB> axiom?（源码级旁证，去注释后）
#
# 注意：缺 olean 的模块会先 `lake build PvsNP.<module>`（只建缺的那几个，不做全库 build）。
# 本脚本只读 PvsNP/ 源码，不改任何 .lean 文件。

set -u

cd "$(dirname "$0")/.." || exit 1

export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"

if command -v timeout >/dev/null 2>&1; then TO="timeout"
elif command -v gtimeout >/dev/null 2>&1; then TO="gtimeout"
else echo "FATAL: 找不到 timeout/gtimeout" >&2; exit 2; fi

BATCH="${BATCH:-20}"
LIMIT="${LIMIT:-900}"
STAMP=$(date +%Y%m%d_%H%M%S)
OUT="${OUT:-$PWD/out/axiom_sweep_$STAMP}"
mkdir -p "$OUT/raw" || exit 1
OUT=$(cd "$OUT" && pwd)

echo "== axiom_sweep =="
echo "OUT=$OUT  BATCH=$BATCH  LIMIT=${LIMIT}s"

# ── 1. 从 verify_all.sh 抽清单（唯一真源）──────────────────────────────────
python3 - "$OUT" <<'PY' || exit 1
import re, sys, pathlib
out = pathlib.Path(sys.argv[1])
txt = pathlib.Path('verify_all.sh').read_text(encoding='utf-8')
m = re.search(r'FILES=\((.*?)\n\)', txt, re.S)
if not m:
    sys.exit('FATAL: verify_all.sh 里找不到 FILES=(...)')
names = []
for line in m.group(1).split('\n'):
    line = line.strip()
    if not line or line.startswith('#'):
        continue
    names.append(line)
(out / 'files.txt').write_text('\n'.join(names) + '\n', encoding='utf-8')
print(f"清单 {len(names)} 条（去重后 {len(set(names))}）")
PY

# ── 2. 补缺 olean（只 build 缺的那几个）─────────────────────────────────────
missing=0
while IFS= read -r m; do
  [ -z "$m" ] && continue
  if [ ! -f ".lake/build/lib/lean/PvsNP/$m.olean" ]; then
    echo "  [build] PvsNP.$m （缺 olean）"
    lake build "PvsNP.$m" >"$OUT/raw/build_$m.log" 2>&1 || { echo "FATAL: build 失败 $m（见 $OUT/raw/build_$m.log）"; exit 1; }
    missing=$((missing+1))
  fi
done < "$OUT/files.txt"
[ "$missing" -gt 0 ] && echo "  补建 $missing 个模块的 olean"

# ── 3. 分批生成 probe → 跑 lean ────────────────────────────────────────────
rm -f "$OUT"/raw/batch_*
split -l "$BATCH" "$OUT/files.txt" "$OUT/raw/batch_"

python3 - "$OUT" <<'PY' || exit 1
# 生成每批的 probe.lean：文件头先放该批全部 import，然后逐个 `#print axioms`
import json, pathlib, re, sys
out = pathlib.Path(sys.argv[1])

DECL_RE = re.compile(
    r'^(?:private |protected |noncomputable |partial |unsafe |@\[[^\]]*\]\s*)*'
    r'(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\s+'
    r"([A-Za-z_\u00c0-\u1fff\u2100-\u23ff'0-9.₀-₟]+)")

def decls_from_source(m):
    """没有 ilean 时的兜底：按 namespace/end 栈还原全名（只处理顶层声明）。"""
    src = pathlib.Path(f'PvsNP/{m}.lean').read_text(encoding='utf-8', errors='replace')
    stack, out_ = [], []
    for line in src.split('\n'):
        s = line.strip()
        if s.startswith('namespace '):
            stack.append(s.split(None, 1)[1].strip()); continue
        if s == 'section' or s.startswith('section '):
            stack.append(None); continue
        if s.startswith('end') and (s == 'end' or s[3] in ' \t'):
            if stack: stack.pop()
            continue
        mm = DECL_RE.match(s)
        if mm:
            name = mm.group(2)
            if name in ('where',):
                continue
            pref = '.'.join(x for x in stack if x)
            out_.append(f'{pref}.{name}' if pref else name)
    return out_

used_src = []
for batch in sorted((out/'raw').glob('batch_*')):
    if batch.suffix:
        continue
    mods = [l.strip() for l in batch.read_text().split('\n') if l.strip()]
    imports, prints, maprows = [], [], []
    for m in mods:
        ip = pathlib.Path(f'.lake/build/lib/lean/PvsNP/{m}.ilean')
        if ip.exists():
            decls = list(json.load(open(ip))['decls'].keys())
        else:
            decls = decls_from_source(m)
            used_src.append(m)
        imports.append(f'import PvsNP.{m}')
        for d in decls:
            prints.append('#print axioms ' + d)
            maprows.append(f'{d}\t{m}')
    (out/'raw'/f'{batch.name}.lean').write_text(
        '\n'.join(imports + prints) + '\n', encoding='utf-8')
    (out/'raw'/f'{batch.name}.map').write_text('\n'.join(maprows) + '\n', encoding='utf-8')
if used_src:
    print('NOTE 缺 ilean、改用源码兜底抽取声明名：', ' '.join(used_src))
PY

total_logs=0
for probe in "$OUT"/raw/batch_*.lean; do
  [ -f "$probe" ] || continue
  base="${probe%.lean}"
  echo "  [lean] $(basename "$base")  ($(grep -c '^#print axioms' "$probe") 个常量)"
  "$TO" "$LIMIT" lake env lean "$probe" >"${base}.log" 2>&1
  rc=$?
  if [ $rc -ne 0 ]; then
    # 注意：个别 #print axioms 报 unknown constant 也会让 rc≠0，但其它行照样有输出。
    # 只有一条 'depends on axioms' 都没有才算真失败。
    if ! grep -q "depends on any axioms\|depends on axioms" "${base}.log"; then
      echo "FAIL 批 $(basename "$base") rc=$rc（见 ${base}.log）"
      exit 1
    fi
    echo "  (批内有个别 error 行，rc=$rc，按解析结果为准)"
  fi
  total_logs=$((total_logs+1))
done
echo "  跑完 $total_logs 批"

# ── 4. 解析 + 汇总 ────────────────────────────────────────────────────────
python3 - "$OUT" <<'PY'
import pathlib, re, sys, collections

out = pathlib.Path(sys.argv[1])
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

decl2mod = {}
for mp in sorted((out/'raw').glob('batch_*.map')):
    for line in mp.read_text(encoding='utf-8').split('\n'):
        if '\t' in line:
            d, m = line.split('\t')[:2]
            decl2mod[d] = m

recs = []            # (decl, axioms list)
unresolved = []      # 名字打不出来的（private / 依赖被裁剪等）
for log in sorted((out/'raw').glob('batch_*.log')):
    text = log.read_text(encoding='utf-8', errors='replace')
    # 续行合并：新记录以 ' 开头
    joined = []
    for ln in text.split('\n'):
        if ln.startswith("'"):
            joined.append(ln)
        elif joined and ln.startswith(' ') and not ln.startswith('  '):
            joined[-1] += ' ' + ln.strip()
    for ln in joined:
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]\s*$", ln)
        if m:
            ax = [a.strip() for a in m.group(2).split(',') if a.strip()]
            recs.append((m.group(1), ax)); continue
        m = re.match(r"^'([^']+)' does not depend on any axioms\s*$", ln)
        if m:
            recs.append((m.group(1), []))

seen = set()
for d, _ in recs:
    seen.add(d)
checked = [(d, ax) for d, ax in recs if d in decl2mod]

def classify(ax):
    if any('sorryAx' in a for a in ax): return 'sorry'
    nat = [a for a in ax if ('native_decide' in a or a.endswith('ofReduceBool') or 'trustCompiler' in a)]
    if nat: return 'native'
    extra = [a for a in ax if a not in ALLOWED]
    if extra: return 'custom'
    return 'clean'

per = collections.defaultdict(lambda: dict(decls=0, clean=0, native=0, sorry=0, custom=0))
dirty = []
for d, ax in checked:
    mod = decl2mod[d]; k = classify(ax)
    per[mod]['decls'] += 1
    per[mod][k] += 1
    if k != 'clean':
        dirty.append((mod, d, k, ax))

def order(mods):
    fl = [l.strip() for l in (out/'files.txt').read_text().split('\n') if l.strip()]
    idx = {m: i for i, m in enumerate(fl)}
    return sorted(mods, key=lambda m: idx.get(m, 10**6))

rows = ['module\tdecls\tclean\tnative\tsorry\tcustom']
for m in order(per):
    r = per[m]
    rows.append(f"{m}\t{r['decls']}\t{r['clean']}\t{r['native']}\t{r['sorry']}\t{r['custom']}")
(out/'summary.tsv').write_text('\n'.join(rows) + '\n')

drows = ['module\tdecl\tclass\taxioms']
for mod, d, k, ax in dirty:
    drows.append(f"{mod}\t{d}\t{k}\t[{', '.join(ax)}]")
(out/'dirty.tsv').write_text('\n'.join(drows) + '\n')

total_mods = len(order(per))
n_decl = sum(v['decls'] for v in per.values())
clean_files = [m for m in order(per) if per[m]['native'] == 0 and per[m]['sorry'] == 0 and per[m]['custom'] == 0]
nat_files   = [m for m in order(per) if per[m]['native'] > 0]
bad_files   = [m for m in order(per) if per[m]['sorry'] > 0 or per[m]['custom'] > 0]
nat_decls   = [(m, d, ax) for m, d, k, ax in dirty if k == 'native']
sorry_decls = [(m, d, ax) for m, d, k, ax in dirty if k == 'sorry']
cust_decls  = [(m, d, k, ax) for m, d, k, ax in dirty if k == 'custom']

print()
print(f"扫描模块 {total_mods} 个，常量 {n_decl} 个（#print axioms 解析成功 {len(checked)}）")
if len(seen - set(decl2mod)):
    print(f"未解析(不在 ilean 里): {len(seen - set(decl2mod))}")
print(f"① 完全干净（仅三公理）: {len(clean_files)} 个文件")
print(f"② 依赖 native 公理:    {len(nat_files)} 个文件 / {len(nat_decls)} 个常量")
print(f"③ sorry 或自定义 axiom: {len(bad_files)} 个文件 / {len(sorry_decls) + len(cust_decls)} 个常量")
print()
if nat_files:
    print("── ② native 文件与常量数 ──")
    for m in nat_files:
        print(f"  {m}\t{per[m]['native']}/{per[m]['decls']}")
if bad_files:
    print("── ③ 不干净文件 ──")
    for m in bad_files:
        print(f"  {m}\tsorry={per[m]['sorry']} custom={per[m]['custom']}")
    for m, d, ax in sorry_decls:
        print(f"   SORRY {m} :: {d}")
    for m, d, k, ax in cust_decls:
        print(f"   CUSTOM {m} :: {d}  {ax}")

# 源码级旁证：去注释后 grep sorry / native_decide / axiom 声明
def strip_comments(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j; continue
        out.append(src[i]); i += 1
    return ''.join(out)

hints = ['module\tsorry\tnative_decide\taxiom_decl']
for m in order(per):
    p = pathlib.Path(f'PvsNP/{m}.lean')
    s = strip_comments(p.read_text(encoding='utf-8', errors='replace')) if p.exists() else ''
    hints.append('\t'.join([m,
        'yes' if re.search(r'\bsorry\b', s) else 'no',
        'yes' if 'native_decide' in s else 'no',
        'yes' if re.search(r'^\s*axiom\s+\S', s, re.M) else 'no']))
(out/'source_hints.tsv').write_text('\n'.join(hints) + '\n')
PY

echo
echo "产物目录: $OUT"
echo "  summary.tsv（每文件计数）  dirty.tsv（逐条不干净常量）  source_hints.tsv（源码旁证）"
echo "================================"
grep -c "" "$OUT/dirty.tsv" | awk '{print "dirty.tsv 行数(含表头): "$1}'
