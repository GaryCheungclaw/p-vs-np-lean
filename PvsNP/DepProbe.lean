/-
  PvsNP/DepProbe.lean — 依赖闭包探针（tools/axiom_audit.py 生成）
  对 6 条关键定理做「常量级正向闭包」：
    * closure    = 传递闭包里出现的常量个数
    * axioms     = 闭包内遇到的公理
    * forbidden  = 闭包 ∩ 禁写清单（空真/恒真/过度声明/条件式 条目）
  运行：lake build PvsNP.DepProbe && lake env lean PvsNP/DepProbe.lean
-/
import PvsNP.Width3Capacity
import PvsNP.Width3Capacity5
import PvsNP.Width3Capacity5Eq
import PvsNP.Width3Capacity6Witness
import PvsNP.Width3Capacity6
import PvsNP.Width3Capacity7Witness
import PvsNP.Width3Capacity7Face
import PvsNP.Width3Capacity8Witness
import PvsNP.Width3Capacity8Face47
import PvsNP.Width3Capacity8Face
import PvsNP.Width3Capacity9Witness
import PvsNP.Width3Capacity10Witness
import PvsNP.Width3Capacity11Witness
import PvsNP.Width3Capacity12Witness
import PvsNP.PigeonholeN
import PvsNP.Depth2ParityEndToEnd
import PvsNP.KillWideTerms
import PvsNP.FssAssembly
import PvsNP.SwitchingPerTerm
import PvsNP.CircuitDnfBridge
import PvsNP.RestrictionExpectation
import PvsNP.SwitchingInstance
import PvsNP.PackingBridge

open Lean in
run_cmd do
  let env ← getEnv
  -- 5+1 条关键定理（论文载荷最重的几条）
  let roots : Array Name := #[
    `PvsNP.Width3Capacity8Face47.cap8_le_47,
    `PvsNP.Width3Capacity6.maxCapacity3_6_eq,
    `PvsNP.Depth2ParityEndToEnd.parity_dnf_terms_lower_bound,
    `PvsNP.KillWideTerms.kill_wide_exists,
    `PvsNP.PigeonholeN.card_le_of_definableN,
    `PvsNP.CircuitDnfBridge.circuit_parity_implies_wide]
  -- 禁写清单：审计标为 空真 / 恒真 / 过度声明 / 条件式 的定理
  let forbidden : Array Name := #[
    `PvsNP.Depth2ParityEndToEnd.depth2_parity_needs_wide_term,
    `PvsNP.Depth2ParityEndToEnd.depth2_parity_exponential,
    `PvsNP.FssAssembly.restricted_vars_le,
    `PvsNP.FssAssembly.fss_step,
    `PvsNP.FssAssembly.iterated_kill,
    `PvsNP.SwitchingPerTerm.badWeight_le_perTermSum,
    `PvsNP.SwitchingPerTerm.badWeight_le_wideCount,
    `PvsNP.SwitchingPerTerm.badWeight_le_widthMul,
    `PvsNP.Width3Capacity9Face.cap9_le_84,
    `PvsNP.Width3Capacity10Face.cap10_le_152,
    `PvsNP.Width3Capacity11Face.cap11_le_278,
    `PvsNP.Width3Capacity12Face.cap12_le_512,
    `PvsNP.Width3Capacity13Face.cap13_le_944,
    `PvsNP.PackingBridge.card_le_of_packing_bound,
    `PvsNP.Width3Capacity8Face.face_split_no_strict]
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
            stack := stack ++ v.type.getUsedConstants.toArray ++ v.value.getUsedConstants.toArray
          | .thmInfo v =>
            stack := stack ++ v.type.getUsedConstants.toArray ++ v.value.getUsedConstants.toArray
          | .opaqueInfo v =>
            stack := stack ++ v.type.getUsedConstants.toArray ++ v.value.getUsedConstants.toArray
          | .ctorInfo v => stack := stack ++ v.type.getUsedConstants.toArray
          | .recInfo v => stack := stack ++ v.type.getUsedConstants.toArray
          | .inductInfo v =>
            stack := stack ++ v.type.getUsedConstants.toArray ++ v.ctors.toArray
          | .quotInfo _ => pure ()
    let hits := forbidden.filter (fun f => seen.contains f)
    let pvsnp := seen.toArray.filter (fun n => n.toString.startsWith "PvsNP.")
    let pvThm := pvsnp.filter (fun n => match env.find? n with
      | some (.thmInfo _) => true
      | _ => false)
    logInfo m!"ROOT {r}: closure={seen.size} pvsnpConsts={pvsnp.size} pvsnpTheorems={pvThm.size} axioms={axs.toArray.toList}"
    logInfo m!"  FORBIDDEN_HITS={hits.toArray.toList}"
    if pvThm.size > 0 then
      let cap := 40
      let shown := (pvThm.toList.take cap).map (fun n => n.toString)
      let tail := if pvThm.size > cap then s!" …(+{pvThm.size - cap} more)" else ""
      logInfo m!"  PVSNP_DEPS={String.intercalate " " shown}{tail}"
  logInfo m!"DONE dep-probe"
