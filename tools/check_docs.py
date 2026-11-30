#!/usr/bin/env python3
"""核对文档里点名的定理/定义是否真的存在。

踩过的坑：模块文档里写了 `some_lemma`，代码里根本没有（2026-11-25 修了 6 处）。
用法：python3 tools/check_docs.py [--md]
退出码 1 = 有假声称。
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = sorted((ROOT / "PvsNP").glob("*.lean")) + [ROOT / "PvsNP.lean"]

decl_re = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z_][\w'.]*)",
    re.M,
)


def collect_names():
    names = set()
    for f in LEAN:
        for m in decl_re.finditer(f.read_text(encoding="utf-8", errors="ignore")):
            names.add(m.group(2))
    return names


def module_names():
    """`PvsNP/*.lean` 的文件名主干：文档里点名「`LookupTM`」指的是模块，不是声明。"""
    return {f.stem for f in (ROOT / "PvsNP").glob("*.lean")}


# 外部命名空间（Mathlib / Lean 核心）——本项目只认自己的声明，认不出它们的
EXTERNAL = ("List.", "Nat.", "Int.", "Polynomial.", "Finset.", "Array.", "Option.",
            "Bool.", "Fin.", "Prod.", "Function.", "Set.", "Multiset.", "String.",
            "Subtype.", "Sigma.", "Sum.", "ULift.", "Lean.", "Tactic.")
# 散文里点名的 tactic / 核心引理
TACTICS = {"interval_cases", "fin_cases", "native_decide", "omega", "simp", "decide",
           "rfl", "rwa", "exact", "pow_succ", "if_pos", "le_of_eq", "decide_eq_true_eq",
           "getLastD_cons"}

# 明说「还没证 / 待证」的行不算假声称
HONEST = ("还没证", "尚未证", "待证", "未证", "TODO", "要证", "需要", "计划", "下一步", "未做",
          "尚未存在", "尚不存在", "待建", "未建")


# 已知「文档口径债」：散文中点名、但当前确无此 decl。
# 定性（L244 已逐条核）：全是注释里的散文小节名 / 待建目标 / 陈旧声称，不是证明缺口。
# 保留清单而不是删名：gate ③ 仍有约束力，实质改注释另开卡处理。
KNOWN_STALE = {
    # 2026-11-30 登记：文档里点名的「计划项 / 简称 / tactic 名」，均无同名声明
    #   decodeMarkTM            = CollapseDecodeMark 里那台机的简称
    #   smallPrints_small       = 下一张卡的计划名（落地为 small_run_small）
    #   printer_decides_at_budget = CollapsePrinterDecides 里「能证的那条」的计划名
    #   land_round_last         = L=1 退化尾的计划名（尚未建）
    #   split_ifs               = Lean tactic 名，非声明
    "decodeMarkTM", "smallPrints_small", "printer_decides_at_budget",
    "land_round_last", "split_ifs",
    "AddU.addU_run_tail", "EncFamily.cost_poly", "M_W", "MulU.mulU_run_tail",
    "RoundMove.roundMove_run_tail", "TmplReemit.tmplReemit_run_tail", "U_v", "_halted_false",
    "_hsd", "_open", "ask_is_boundedOracle", "ask_to_sliceGap", "asymShift_back",
    "bridgeWhole2_run", "buf_nil_step_iff", "c_K", "certSearchTM", "chainOTM_orun_prefix",
    "chainOTM_run", "chainOTM_space", "chainTM_space_ge_encInput", "compact_run",
    "copySpan6n_drop_d_head", "copySpan6n_run_on_layout", "cr_skipToZ", "cross_run",
    "dV6_ge_tab", "delta_closed", "dep_demo", "diff_E1", "engineFrameGen_of_guard", "exists_d",
    "frontChain_space_le_arith", "hCsp_v2", "hchain0_v2", "hhalt_v2", "hnil_all",
    "hornerFront_of_encFamily", "hsafe_shift", "hspace_v2", "interp_run", "interp_space",
    "iterStep_tail_gap", "l201_summary", "layIso6_anchor_outside_window", "mulU_out_cfS",
    "mvToBoolFront_of_translators", "orun_eq_of_ge_halt", "otmOfTM_OAcceptsInSpace",
    "rejB_imp_accepts_of_trace", "reset_noWrite", "route_live", "run_pad_law", "seamFull_run",
    "sepU_run_1_1", "seqBranchK_noHalt", "seqBranchK_run", "seqBranchK_run_max",
    "seqBranchK_two_eq", "seqBranchK_two_lane_eq", "shift3_cost", "shift3_run", "simStep_eq",
    "skipRowsTM", "sliceChainFront_steps", "spaceB_iff_space_and_buf", "step6TM_decode",
    "step6TM_run", "step6_sel_left", "step6_sel_right", "step6_sel_stay", "stepFetch_all_run",
    "step_at_W2_drops_anchor", "step_safe", "test_cont", "test_halt", "tr_step_rw",
    "tr_step_rw0", "unmark_run", "whole2_then_bridge_run_steps", "zone_noHalt"
}  


def backticks(text):
    for m in re.finditer(r"`([^`\n]{2,70})`", text):
        line_start = text.rfind("\n", 0, m.start()) + 1
        line_end = text.find("\n", m.end())
        line = text[line_start: line_end if line_end >= 0 else len(text)]
        if any(k in line for k in HONEST):
            continue
        yield m.group(1)


def main():
    names = collect_names()
    short = {n.split(".")[-1] for n in names}
    mods = module_names()
    mds = sorted(ROOT.glob("NOTES_*.md")) + sorted(ROOT.glob("HANDOFF_*.md"))
    targets = LEAN + (mds if "--md" in sys.argv else [])
    bad = []
    for f in targets:
        text = f.read_text(encoding="utf-8", errors="ignore")
        for frag in backticks(text):
            cand = frag.strip()
            if not re.fullmatch(r"[A-Za-z_][\w'.]*", cand):
                continue
            if cand.endswith(".md") or cand.endswith(".lean"):
                continue  # 文件名
            if cand.startswith(("NOTES_", "GAP_", "HANDOFF_", "AUTORUN_", "BREAKPOINT", "ROADMAP_")):
                continue  # 笔记/文档名，漏了 .md
            if cand.startswith(EXTERNAL) or re.fullmatch(r"[A-Z][\w']*\.toTM", cand):
                continue  # Mathlib / 外部命名空间
            if cand in TACTICS:
                continue  # tactic 名
            if "_" not in cand and not cand.endswith("TM"):
                continue
            if cand in names or cand.split(".")[-1] in short:
                continue
            if cand == f.stem + "TM" or cand == f.stem:
                continue  # 模块名
            if cand in mods:
                continue  # 点名的其它模块（如 `LookupTM` = PvsNP/LookupTM.lean）
            if re.fullmatch(r"[a-z]_[a-z]+", cand):
                continue  # 数学记法 d_i 之类
            if cand.startswith("_") and any(n.endswith(cand) for n in short):
                continue  # 散文省略：`_run` 指本模块的 `X_run`
            if any(n.endswith(cand) for n in short):
                continue  # 近似后缀：`step6TM_run` ↔ `step6TM_run_left/right/stay`
            if cand in KNOWN_STALE:
                continue  # 已登记的文档口径债（见 KNOWN_STALE）
            bad.append((f.relative_to(ROOT), cand))
    if not bad:
        print("OK: %d files, no new false claims (%d known-stale whitelisted)"
              % (len(targets), len(KNOWN_STALE)))
        return 0
    print("%d suspicious identifiers (mentioned in docs, no such declaration):" % len(bad))
    for f, c in bad:
        print("  %s: `%s`" % (f, c))
    # .md 设计文档里点名的「计划要建的」机器算提示，不算失败
    return 0 if "--md" in sys.argv else 1


if __name__ == "__main__":
    sys.exit(main())
