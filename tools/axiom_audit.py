#!/usr/bin/env python3
"""tools/axiom_audit.py — 「可背书」定理的公理闭包 + 依赖闭包审计（读者可复现）

回答审稿人第 2 条：论文台账里 26 条「可背书」定理，到底有没有偷偷依赖
`sorryAx`、额外公理，或仓库自己标为「空真/恒真/过度声明」的定理。

做两件事：
  1) `#print axioms`（Lean 传递地收集公理）→ 只允许 propext / Classical.choice / Quot.sound
  2) 常量级正向闭包（对 6 条最关键的）→ 把传递闭包里出现过的常量全列出来，
     与「禁写清单」（审计标为非可背书的定理名）求交

用法
  python3 tools/axiom_audit.py --gen              # 生成探针文件（确定性，可 diff）
  python3 tools/axiom_audit.py --gen --check      # 只检查已生成的文件是否与期望一致
  python3 tools/axiom_audit.py --parse FILE...    # 解析 CI 日志 → paper/axiom_audit.json

远程执行（本机禁 lake/lean，必须走 GitHub Actions；见 tools/ghci.sh）：
  bash tools/ghci.sh "bash tools/axiom_probe.sh" 1 40
  bash tools/ghci.sh "bash tools/dep_probe.sh"   1 40
  python3 tools/axiom_audit.py --parse /tmp/axiom.log /tmp/dep.log
"""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PVSNP = ROOT / "PvsNP"
PAPER = ROOT / "paper"

# ── 允许的公理（Lean 标准三件套）────────────────────────────────────────────
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]

# ── 6 条依赖闭包扫描的根（论文载荷最重的几条）────────────────────────────────
DEP_ROOTS = [
    "PvsNP.Width3Capacity8Face47.cap8_le_47",
    "PvsNP.Width3Capacity6.maxCapacity3_6_eq",
    "PvsNP.Depth2ParityEndToEnd.parity_dnf_terms_lower_bound",
    "PvsNP.KillWideTerms.kill_wide_exists",
    "PvsNP.PigeonholeN.card_le_of_definableN",
    "PvsNP.CircuitDnfBridge.circuit_parity_implies_wide",
]

# ── 禁写清单：paper/WIDTH_ASSESSMENT.md 里状态为 空真/恒真/过度声明/条件式 的定理。
#    只要这 6 条关键定理的传递闭包里出现任何一个，就说明「依赖不干净」。
FORBIDDEN = [
    # 空真
    "PvsNP.Depth2ParityEndToEnd.depth2_parity_needs_wide_term",
    "PvsNP.Depth2ParityEndToEnd.depth2_parity_exponential",
    # 恒真
    "PvsNP.FssAssembly.restricted_vars_le",
    # 过度声明
    "PvsNP.FssAssembly.fss_step",
    "PvsNP.FssAssembly.iterated_kill",
    "PvsNP.SwitchingPerTerm.badWeight_le_perTermSum",
    "PvsNP.SwitchingPerTerm.badWeight_le_wideCount",
    "PvsNP.SwitchingPerTerm.badWeight_le_widthMul",
    "PvsNP.Width3Capacity9Face.cap9_le_84",
    "PvsNP.Width3Capacity10Face.cap10_le_152",
    "PvsNP.Width3Capacity11Face.cap11_le_278",
    "PvsNP.Width3Capacity12Face.cap12_le_512",
    "PvsNP.Width3Capacity13Face.cap13_le_944",
    # 条件式
    "PvsNP.PackingBridge.card_le_of_packing_bound",
    # 方法已证到头、不能当容量上界引用的引理
    "PvsNP.Width3Capacity8Face.face_split_no_strict",
]


# 补录：表格「位置」列提到、但「定理」列只用 ge/eq 概括的那一条上界（同一行结论的两端之一）
SUPPLEMENT = [("3", "maxCapacity3_6_le")]


# ── 1. 从 WIDTH_ASSESSMENT.md 抽「可背书」定理名 ─────────────────────────────
def endorsed_names():
    """读 §0.1 逐定理状态表，返回 [(table_row, name)]，保持表格顺序。"""
    text = (PAPER / "WIDTH_ASSESSMENT.md").read_text(encoding="utf-8")
    start = text.index("## 0.1")
    end = text.index("\n## ", start + 5)
    names, prefix = [], None
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 4 or cells[3] != "可背书":
            continue
        row = cells[0]
        for tok in re.findall(r"`([^`]+)`", cells[1]):
            if any(ch in tok for ch in "/=() ≤<>") or tok.endswith((".py", ".lean")):
                continue
            m = re.fullmatch(r"(.+?)(\d+)(_ge)((?:_\w+)*)", tok)
            if tok.startswith("_"):  # 形如 `_10_ge` / `_11_ge`，用上一条的前缀展开
                if prefix is None:
                    sys.exit(f"无法展开缩写 {tok}（第 {row} 行）")
                tok = prefix + tok[1:]
            elif m:  # 形如 maxCapacity3_9_ge → 记下前缀，供后面的 `_10_ge` 用
                prefix = m.group(1)
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", tok):
                names.append((row, tok))
    return names


# ── 2. 定理名 → (限定名, 模块) 映射：扫源码，不猜 ────────────────────────────
def source_index():
    idx = {}
    decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*"
                      r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)")
    for f in sorted(PVSNP.glob("*.lean")):
        ns, stem = None, f.stem
        for line in f.read_text(encoding="utf-8", errors="ignore").splitlines():
            m = re.match(r"^\s*namespace\s+(\S+)", line)
            if m:
                ns = m.group(1)
                continue
            m = re.match(r"^\s*end\s+(\S+)\s*$", line)
            if m and ns and (m.group(1) == ns or m.group(1) == ns.split(".")[-1]):
                ns = None
                continue
            m = decl.match(line)
            if m and ns:
                idx.setdefault(m.group(1), (f"{ns}.{m.group(1)}", stem))
    return idx


# ── 3. 生成探针 ─────────────────────────────────────────────────────────────
AXIOM_HEADER = """/-
  PvsNP/AxiomProbe.lean — 自动生成（tools/axiom_audit.py），请勿手改。
  对 paper/WIDTH_ASSESSMENT.md 里全部「可背书」定理做 `#print axioms`。
  运行：lake build PvsNP.AxiomProbe && lake env lean PvsNP/AxiomProbe.lean
-/
"""

DEP_HEADER = """/-
  PvsNP/DepProbe.lean — 自动生成（tools/axiom_audit.py），请勿手改。
  对 6 条关键定理做常量级正向闭包，并与禁写清单求交。
  运行：lake build PvsNP.DepProbe && lake env lean PvsNP/DepProbe.lean
-/
"""


def gen_axiom_probe(targets):
    mods = sorted({m for _, _, m in targets})
    body = [AXIOM_HEADER]
    body += [f"import PvsNP.{m}\n" for m in mods]
    body.append("\n-- BEGIN AUDIT（自动生成）\n")
    body += [f"#print axioms {q}\n" for _, q, _ in targets]
    body.append("-- END AUDIT\n")
    return "".join(body)


def gen_dep_probe():
    idx = source_index()
    mods = sorted({idx[q.split(".")[-1]][1] for q in DEP_ROOTS})
    body = [DEP_HEADER]
    body += [f"import PvsNP.{m}\n" for m in mods]
    body.append("""
open Lean in
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[""")
    body.append("\n".join(f"    `{q}," for q in DEP_ROOTS))
    body.append("""
  ]
  let forbidden : Array Name := #[""")
    body.append("\n".join(f"    `{q}," for q in FORBIDDEN))
    body.append("""  ]
  for r in roots do
    let mut seen : NameSet := {}
    let mut axs : NameSet := {}
    let mut stack : Array Name := #[r]
    while stack.size > 0 do
      let c := stack.back!
      stack := stack.pop
      if !seen.contains c then
        seen := seen.insert c
        match env.find? c with
        | none => pure ()
        | some ci =>
          match ci with
          | .axiomInfo _ => axs := axs.insert c
          | .defnInfo v =>
            stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
          | .thmInfo v =>
            stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
          | .opaqueInfo v =>
            stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
          | .ctorInfo v => stack := stack ++ v.type.getUsedConstants
          | .recInfo v => stack := stack ++ v.type.getUsedConstants
          | .inductInfo v =>
            stack := stack ++ v.type.getUsedConstants ++ v.ctors
          | .quotInfo _ => pure ()
    let hits := forbidden.filter (fun f => seen.contains f)
    let pvsnp := seen.toArray.filter (fun n => n.toString.startsWith "PvsNP.")
    let pvThm := pvsnp.filter (fun n => match env.find? n with
      | some (.thmInfo _) => true
      | _ => false)
    logInfo m!"ROOT {r}: closure={seen.size} pvsnpConsts={pvsnp.size} pvsnpTheorems={pvThm.size} axioms={axs.toArray.toList}"
    logInfo m!"  FORBIDDEN_HITS={hits.toList}"
    if pvThm.size > 0 then
      let cap := 40
      let shown := (pvThm.toList.take cap).map (fun n => n.toString)
      let tail := if pvThm.size > cap then s!" …(+{pvThm.size - cap} more)" else ""
      logInfo m!"  PVSNP_DEPS={String.intercalate " " shown}{tail}"
  logInfo m!"DONE dep-probe"
""")
    return "".join(body)


def targets():
    idx = source_index()
    out, missing = [], []
    for row, name in endorsed_names() + SUPPLEMENT:
        if name in idx:
            q, m = idx[name]
            out.append((row, q, m))
        else:
            missing.append((row, name))
    if missing:
        sys.exit(f"源码里找不到这些定理（表格改名了？）：{missing}")
    # 去重保序
    seen, uniq = set(), []
    for t in out:
        if t[1] not in seen:
            seen.add(t[1])
            uniq.append(t)
    return uniq


# ── 4. 解析 CI 日志 ─────────────────────────────────────────────────────────
def parse_axiom_log(text):
    res = {}
    for line in text.splitlines():
        m = re.match(r"^(clean|DIRTY)\t([^\t]+)\t\[(.*)\]$", line.strip())
        if m:
            tag, name, ax = m.groups()
            res[name] = {"axioms": [a.strip() for a in ax.split(",") if a.strip()],
                         "clean": tag == "clean"}
    return res


def parse_dep_log(text):
    # 依赖探针的输出跨行（axioms 列表被 Lean 折行），先按 ROOT 切块再压平
    flat = re.sub(r"\n(?!ROOT |  FORBIDDEN|  PVSNP|DONE)", " ", text)
    out = []
    for line in flat.splitlines():
        m = re.search(r"ROOT (\S+): closure=(\d+) pvsnpConsts=(\d+) pvsnpTheorems=(\d+) "
                      r"axioms=\[(.*?)\]", line)
        if m:
            out.append({"name": m.group(1), "closure": int(m.group(2)),
                        "pvsnp_consts": int(m.group(3)), "pvsnp_theorems": int(m.group(4)),
                        "axioms": [a.strip() for a in m.group(5).split(",") if a.strip()],
                        "forbidden_hits": []})
        m = re.match(r"\s*FORBIDDEN_HITS=\[(.*)\]$", line)
        if m and out:
            out[-1]["forbidden_hits"] = [a.strip() for a in m.group(1).split(",") if a.strip()]
        m = re.match(r"\s*PVSNP_DEPS=(.*)$", line)
        if m and out:
            out[-1]["pvsnp_deps_sample"] = m.group(1).split()
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--gen", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--parse", nargs="*", metavar="LOG")
    args = ap.parse_args()

    if args.gen or args.check:
        ts = targets()
        files = {PVSNP / "AxiomProbe.lean": (gen_axiom_probe(ts), f"{len(ts)} theorems"),
                 PVSNP / "DepProbe.lean": (gen_dep_probe(), f"{len(DEP_ROOTS)} roots / {len(FORBIDDEN)} forbidden")}
        for path, (content, label) in files.items():
            if args.check:
                same = path.exists() and path.read_text(encoding="utf-8") == content
                print(("SAME " if same else "DIFF ") + str(path.relative_to(ROOT)))
            else:
                path.write_text(content, encoding="utf-8")
                print("wrote", path.relative_to(ROOT), f"({label})")
        if args.check:
            print(f"{len(ts)} endorsed theorem names resolved from source")
        return

    if args.parse:
        logs = args.parse
        axiom_raw = Path(logs[0]).read_text(encoding="utf-8", errors="ignore")
        dep_raw = Path(logs[1]).read_text(encoding="utf-8", errors="ignore") if len(logs) > 1 else ""
        ts = targets()
        ax = parse_axiom_log(axiom_raw)
        entries, dirty = [], []
        for row, q, m in ts:
            r = ax.get(q)
            if r is None:
                entries.append({"table_row": row, "name": q, "module": m,
                                "axioms": None, "status": "未跑"})
                continue
            extra = [a for a in r["axioms"] if a not in ALLOWED]
            entries.append({"table_row": row, "name": q, "module": m,
                            "axioms": r["axioms"], "status": "clean" if r["clean"] else "DIRTY",
                            "extra_axioms": extra})
            if extra:
                dirty.append(q)
        deps = parse_dep_log(dep_raw)
        commit = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT,
                                capture_output=True, text=True).stdout.strip()
        data = {
            "generated": subprocess.run(["date", "+%Y-%m-%d %H:%M"], cwd=ROOT,
                                        capture_output=True, text=True).stdout.strip(),
            "commit": commit,
            "allowed_axioms": ALLOWED,
            "source": "paper/WIDTH_ASSESSMENT.md §0.1（状态=可背书）",
            "endorsed_table_rows": len({row for row, _, _ in ts}),
            "theorems_audited": len(entries),
            "not_run": [e["name"] for e in entries if e["status"] == "未跑"],
            "dirty": dirty,
            "theorems": entries,
            "dependency_scan": deps,
            "forbidden_list": FORBIDDEN,
        }
        out = PAPER / "axiom_audit.json"
        out.write_text(json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8")
        print(f"wrote {out.relative_to(ROOT)}: {len(entries)} theorems, "
              f"{len(dirty)} dirty, {len(data['not_run'])} 未跑, {len(deps)} dep roots")
        return

    ap.print_help()


if __name__ == "__main__":
    main()
