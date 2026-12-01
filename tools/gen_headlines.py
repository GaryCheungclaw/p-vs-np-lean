#!/usr/bin/env python3
"""生成 HEADLINES.md —— 从代码导出头条定理清单（勿手改生成物）。

用法：cd projects/frontier/p-vs-np-lean && python3 tools/gen_headlines.py
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PVSNP = ROOT / "PvsNP"

FILES = [
    "BridgeClosed.lean", "BridgeWeak.lean", "NaturalNoPatch.lean",
    "BarrierFinal.lean", "BarrierInf.lean", "BarrierMenu.lean", "BarrierBoth.lean",
    "AlgModel.lean", "AlgDegree.lean", "AlgOracleBit.lean", "AlgClasses.lean",
    "AlgExtFormula.lean", "AlgStatement.lean", "AlgContainsP.lean",
    "AlgOracleCompute.lean", "AlgQueryBound.lean", "OracleMono.lean",
    "AlgSharp.lean", "AlgSharpCounter.lean", "AlgAW.lean",
    "AlgAskedVsSoft.lean", "AlgClean.lean", "Regression.lean",
    "RelativizationBarrier.lean", "SliceGapCert.lean", "CertEnumTM.lean",
    "PhaseSpace.lean", "PhaseSpaceFix.lean", "AcceptBridge.lean",
    "CertVerifyTM.lean", "UnivSimTM.lean", "UniversalSpaceSim.lean",
    "CertSearchAssemble.lean", "TapeDecoder.lean", "BarrierSingle.lean",
    "TapeLayout.lean", "InterpStep.lean", "Audit5Fixes.lean",
    "AlgAskedFree.lean", "AlgMachineSep.lean", "AlgMachineSep2.lean",
]

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

DECL = re.compile(r"^theorem\s+([A-Za-z0-9_'!?]+)")
NS = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
END = re.compile(r"^end(\s+[A-Za-z0-9_.]+)?\s*$")


def scan(path: Path):
    """返回 [(行号, 短名, 当前命名空间, 首行陈述)]"""
    out = []
    stack = []
    lines = path.read_text(encoding="utf-8").splitlines()
    for i, line in enumerate(lines, 1):
        m = NS.match(line)
        if m:
            raw = m.group(1)
            cur = ".".join(stack)
            # 内部 `namespace PvsNP.Natural` 已经是绝对前缀时，替换而非堆叠
            if cur and (raw == cur or raw.startswith(cur + ".")):
                stack = [raw]
            else:
                stack.append(raw)
            continue
        m = END.match(line)
        if m:
            # 只当 `end` 带的子与栈顶同名时才出栈（裸 `end` 多半关的是 section）
            if m.group(1) and stack and stack[-1] == m.group(1).strip():
                stack.pop()
            continue
        m = DECL.match(line)
        if m:
            ns = ".".join(stack)
            name = m.group(1)
            # 陈述：本行后续 + 续行，直到出现 ':=' 或 'by' 或空行
            sig = line.strip()
            j = i
            while (":=" not in sig and not sig.endswith("by") and j < len(lines)
                   and j - i < 6):
                sig += " " + lines[j].strip()
                j += 1
            sig = re.split(r"\s*:=\s*", sig)[0]
            sig = re.sub(r"\s+", " ", sig)
            out.append((i, name, ns, sig[:170]))
    return out


def main():
    rows, unresolved, modules = [], [], []
    for fname in FILES:
        path = PVSNP / fname
        if not path.exists():
            unresolved.append((fname, "-", "文件不存在"))
            continue
        modules.append(f".".join(["PvsNP"] + fname.split(".")[:-1]))
    probe = ["import " + m for m in modules] + ["set_option maxErrors 5000"]
    decls = []
    for fname in FILES:
        path = PVSNP / fname
        if not path.exists():
            continue
        for ln, name, ns, sig in scan(path):
            cands = [f"{ns}.{name}"] if ns else [name]
            decls.append((fname, ln, name, sig, cands))
            for c in cands:
                probe.append(f"#print axioms {c}")
    tmp = Path("/tmp/gen_headlines_probe.lean")
    tmp.write_text("\n".join(probe) + "\n", encoding="utf-8")
    res = subprocess.run(
        ["lake", "env", "lean", str(tmp)], cwd=ROOT,
        capture_output=True, text=True,
        env={**__import__("os").environ,
             "PATH": f"{__import__('os').environ['HOME']}/.elan/bin:"
                     + __import__("os").environ["PATH"]})
    out = res.stdout + res.stderr
    # Lean 会把长公理列表折行（`[propext,\n Classical.choice,\n Quot.sound]`）
    # 先把「下一行以大写字母或字符开头、且上一行还没闭合括号」的续行拼回去。
    joined, buf = [], ""
    for raw in out.splitlines():
        if buf:
            buf += " " + raw.strip()
        else:
            buf = raw
        if buf.count("[") > buf.count("]"):
            continue
        joined.append(buf)
        buf = ""
    if buf:
        joined.append(buf)
    axioms = {}
    for line in joined:
        s = line.strip()
        m = re.search(r"^'(.*)' depends on axioms:\s*\[(.*)\]", s)
        if m:
            axioms[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
            continue
        m = re.search(r"^'(.*)' does not depend on any axioms", s)
        if m:
            axioms[m.group(1)] = []

    bad = []
    for fname, ln, name, sig, cands in decls:
        hit = next((c for c in cands if c in axioms), None)
        if hit is None:
            unresolved.append((fname, str(ln), name))
            continue
        ax = axioms[hit]
        over = [a for a in ax if a not in ALLOWED]
        rows.append((hit, f"{fname}:{ln}", ", ".join(ax) or "（无）", over, sig))
        if over:
            bad.append((hit, over))

    md = []
    md.append("# HEADLINES —— 由 `tools/gen_headlines.py` 生成，**勿手改**")
    md.append("")
    md.append(f"抓取文件：{len(modules)} 个　｜　解析成功：{len(rows)} 条　｜　"
              f"未解析：{len(unresolved)} 条")
    md.append("")
    md.append("| 定理 | 文件:行 | 公理 | 超出许可公理？ |")
    md.append("|---|---|---|---|")
    for full, loc, ax, over, _sig in rows:
        md.append(f"| `{full}` | `{loc}` | `{ax}` | {'**是**' if over else '否'} |")
    md.append("")
    md.append("## 1. 超出许可公理的（应为空）")
    md.append("")
    if bad:
        for full, over in bad:
            md.append(f"- `{full}`：{over}")
    else:
        md.append("（空 —— 全部只依赖 `propext` / `Classical.choice` / `Quot.sound`）")
    md.append("")
    md.append("## 2. 未能解析的名字")
    md.append("")
    if unresolved:
        for fname, ln, nm in unresolved:
            md.append(f"- `{fname}:{ln}` —— `{nm}`")
    else:
        md.append("（空）")
    md.append("")
    md.append("## 3. 用法")
    md.append("")
    md.append("```bash")
    md.append("cd projects/frontier/p-vs-np-lean && python3 tools/gen_headlines.py")
    md.append("```")
    md.append("")
    (ROOT / "HEADLINES.md").write_text("\n".join(md), encoding="utf-8")
    print(f"rows={len(rows)} unresolved={len(unresolved)} over_axiom={len(bad)}")
    if bad:
        print("!! 超出许可公理：", bad)
        sys.exit(1)


if __name__ == "__main__":
    main()
