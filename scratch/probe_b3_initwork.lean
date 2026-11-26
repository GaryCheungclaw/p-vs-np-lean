import PvsNP.EnumLoop

/-! 探针 T7 第三批 · 第 1 件：`initWorkTM` 真跑（`TM.init` → 2 步 → 在家形状 → 接 `loopTM`）。 -/

set_option maxRecDepth 100000

namespace ProbeB3

open PvsNP PvsNP.EnumLoop PvsNP.Count

/-- 内层机（`m=2`）：只拒绝候选 `10`（`[true,false]`），其余接受；带子原样回原位。
与 `scratch/probe_rev_run.lean` 的 `Bmix` 同一台（`InnerOK Bmix 2 3` 已证）。 -/
def Bmix : TM (Fin 6) (Option Bool) where
  start := 0
  accept := 2
  reject := 3
  blank := none
  inp := some
  δ := fun q g =>
    match q with
    | 0 => (match g with
            | some true => (1, some true, Dir.right)
            | _ => (2, g, Dir.stay))
    | 1 => (match g with
            | some true => (4, some true, Dir.left)
            | some false => (5, some false, Dir.left)
            | none => (2, none, Dir.stay))
    | 4 => (2, g, Dir.stay)
    | 5 => (3, g, Dir.stay)
    | 2 => (2, g, Dir.stay)
    | _ => (3, g, Dir.stay)

def sc : Option Bool → String
  | none => "_"
  | some false => "0"
  | some true => "1"

def tapes (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) : String :=
  String.join (l.map sc) ++ " ⟨" ++ sc a ++ "⟩ " ++ String.join (r.map sc)

def stQ : Fin 6 ⊕ Fin 6 → String
  | Sum.inl v => s!"L{v.val}"
  | Sum.inr v => s!"C{v.val}"

def showQ (c : Cfg (Fin 6 ⊕ Fin 6) (Option Bool)) : String :=
  s!"{stQ c.state} | {tapes c.left c.head c.right}"

def stQQ : (Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6) → String
  | Sum.inl (Sum.inl v) => s!"⟨L{v.val}"
  | Sum.inl (Sum.inr v) => s!"⟨C{v.val}"
  | Sum.inr (Sum.inl v) => s!"L{v.val}"
  | Sum.inr (Sum.inr v) => s!"C{v.val}"

def showQQ (c : Cfg ((Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6)) (Option Bool)) : String :=
  s!"{stQQ c.state} | {tapes c.left c.head c.right}"

-- ① 非空输入：`init [1,0]` → 第 0/1/2 步（第 2 步 = 在家形状，左文 [none]、头在最低位）
#eval showQ ((initWorkTM Bmix).init [true, false])
#eval showQ ((initWorkTM Bmix).run 1 ((initWorkTM Bmix).init [true, false]))
#eval showQ ((initWorkTM Bmix).run 2 ((initWorkTM Bmix).init [true, false]))
#eval showQ (homeAt (Sum.inl Bmix.start) [true, false])
#eval ((initWorkTM Bmix).run 2 ((initWorkTM Bmix).init [true, false])
  == homeAt (Sum.inl Bmix.start) [true, false])

-- ② 空输入
#eval showQ ((initWorkTM Bmix).run 2 ((initWorkTM Bmix).init []))
#eval ((initWorkTM Bmix).run 2 ((initWorkTM Bmix).init []) == homeAt (Sum.inl Bmix.start) [])

/-- 全链路机器：`initWorkTM ▸ loopTM`。 -/
abbrev FULL : TM ((Fin 6 ⊕ Fin 6) ⊕ (Fin 6 ⊕ Fin 6)) (Option Bool) :=
  (initWorkTM Bmix).seq (loopTM Bmix)

-- ③ 全链路：输入候选 `10`（内层机会拒绝它）→ 前置 2 + 交接 1 + 内层 3 + 交接 1 = 7 步接受
#eval showQQ (FULL.init [true, false])
#eval showQQ (FULL.run 3 (FULL.init [true, false]))
#eval showQQ (FULL.run 6 (FULL.init [true, false]))
#eval showQQ (FULL.run 7 (FULL.init [true, false]))
#eval (FULL.run 7 (FULL.init [true, false])
  == seqWrap (homeAt (Sum.inr 4 : Fin 6 ⊕ Fin 6) [true, false]))

-- ④ 对照：输入候选 `00`（内层机接受它，整机改去试下一个候选，计数器动）
#eval showQQ (FULL.run 7 (FULL.init [false, false]))

end ProbeB3
