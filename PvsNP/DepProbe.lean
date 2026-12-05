/-
  PvsNP/DepProbe.lean — 自动生成（tools/axiom_audit.py），请勿手改。
  对 6 条关键定理做常量级正向闭包，并与禁写清单求交。
  运行：lake build PvsNP.DepProbe && lake env lean PvsNP/DepProbe.lean
-/
import PvsNP.CircuitDnfBridge
import PvsNP.Depth2ParityEndToEnd
import PvsNP.KillWideTerms
import PvsNP.PigeonholeN
import PvsNP.Width3Capacity6Witness
import PvsNP.Width3Capacity8Face47

open Lean in
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[    `PvsNP.Width3Capacity8Face47.cap8_le_47,
    `PvsNP.Width3Capacity6.maxCapacity3_6_eq,
    `PvsNP.Depth2ParityEndToEnd.parity_dnf_terms_lower_bound,
    `PvsNP.KillWideTerms.kill_wide_exists,
    `PvsNP.PigeonholeN.card_le_of_definableN,
    `PvsNP.CircuitDnfBridge.circuit_parity_implies_wide,
  ]
  let forbidden : Array Name := #[    `PvsNP.Depth2ParityEndToEnd.depth2_parity_needs_wide_term,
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
    `PvsNP.Width3Capacity8Face.face_split_no_strict,  ]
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
