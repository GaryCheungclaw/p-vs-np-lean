/-
# S2-N70 · 通用空间模拟机：能跑、结果对、空间账平（不做内联）

详见 `CARD_S2-N70_通用空间模拟机.md`。分三段交付：

| 段 | 内容 | 状态 |
|---|---|---|
| §1 | `MachineCode` + `encodeMachine` / `decodeMachine` + `decode_encode` | ✅ |
| §2 | `simStep`（读编码、查表、改带改状态）+ **核心正确性** `project ∘ simStep = TM.step ∘ project` | ✅ |
| §3 | 空间账（系数显式）：每步最多 +1 格，`t` 步 ≤ 初始格数 + `t`（+ 编码长度，若要搬上带） | ✅ |

**明确不做**：不内联 `codeQuery`、不判定任何具体语言、不追求多项式时间。
本文件不改任何已存在 `.lean`，不动 `SpaceDecider` 接口。

编码方案（全部一元，最省证明）：`encodeNat n = 1^n 0`，机器 = 9 个头部自然数
（`k, m, start, accept, reject, blank, inp0, inp1, 规则数`）+ 每条规则 5 个数
（`s, a, s', a', dir`），按序拼成一元串。
-/

import PvsNP.SpaceSim

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace PvsNP
namespace UniversalSpaceSim

open PvsNP

/-! ## §1 机器编码与解码 -/

/-- 一条转移规则：状态 `s`、读符号 `a` ⟹ 新状态 `s'`、写 `a'`、方向 `dir`
（`0 = 左`、`1 = 右`、其它 `= 不动`）。 -/
structure Rule where
  s : ℕ
  a : ℕ
  s' : ℕ
  a' : ℕ
  dir : ℕ
  deriving DecidableEq, Repr

/-- 有限机器的编码：状态数 `k`、字母表大小 `m`、停机态、空白符、输入映射
（`inp0`/`inp1` 是 `false`/`true` 的像）、转移表。 -/
structure MachineCode where
  k : ℕ
  m : ℕ
  start : ℕ
  accept : ℕ
  reject : ℕ
  blank : ℕ
  inp0 : ℕ
  inp1 : ℕ
  rules : List Rule
  deriving Repr

/-- 一条规则摊平成 5 个自然数。 -/
def Rule.toNats (r : Rule) : List ℕ := [r.s, r.a, r.s', r.a', r.dir]

/-- 5 个自然数拼回一条规则。 -/
def Rule.ofNats : List ℕ → Option Rule
  | [s, a, s', a', d] => some ⟨s, a, s', a', d⟩
  | _ => none

/-- 机器摊平成自然数序列：9 个头部 + 规则（每条 5 个）。 -/
def MachineCode.toNats (c : MachineCode) : List ℕ :=
  [c.k, c.m, c.start, c.accept, c.reject, c.blank, c.inp0, c.inp1, c.rules.length]
    ++ c.rules.flatMap Rule.toNats

/-- 一元编码：`n ↦ 1^n 0`。 -/
def encodeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- 自然数序列的一元编码（直接拼接）。 -/
def encodeNats (l : List ℕ) : List Bool := l.flatMap encodeNat

/-- 解码一个一元自然数，返回 (值, 剩余)。 -/
def decodeNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (decodeNat rest).map (fun p => (p.1 + 1, p.2))

/-- 解码恰好 `n` 个一元自然数，返回 (序列, 剩余)。 -/
def decodeNats : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, rest => some ([], rest)
  | n + 1, bs =>
      match decodeNat bs with
      | none => none
      | some (v, rest) => (decodeNats n rest).map (fun p => (v :: p.1, p.2))

/-- 把 `n` 组、每组 5 个数拼成 `n` 条规则。 -/
def chunks5 : ℕ → List ℕ → Option (List Rule)
  | 0, _ => some []
  | n + 1, a :: b :: c :: d :: e :: rest =>
      (chunks5 n rest).map (fun rs => ⟨a, b, c, d, e⟩ :: rs)
  | _, _ => none

/-- 比特串解码成机器编码。 -/
def decodeMachine (bs : List Bool) : Option MachineCode :=
  match decodeNats 9 bs with
  | none => none
  | some (h, rest) =>
      match h with
      | [k, m, start, accept, reject, blank, i0, i1, nr] =>
          match decodeNats (5 * nr) rest with
          | none => none
          | some (rs, rest2) =>
              match chunks5 nr rs with
              | none => none
              | some rules => some ⟨k, m, start, accept, reject, blank, i0, i1, rules⟩
      | _ => none

/-- 比特串编码成机器。 -/
def encodeMachine (c : MachineCode) : List Bool := encodeNats c.toNats

/-- 解码一元自然数：`1^n 0 ++ rest` ⟹ `(n, rest)`。 -/
theorem decodeNat_encode (n : ℕ) (rest : List Bool) :
    decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  induction n generalizing rest with
  | zero => simp [encodeNat, decodeNat]
  | succ n ih =>
      have h : encodeNat (n + 1) ++ rest
          = true :: (encodeNat n ++ rest) := by
        simp [encodeNat, List.replicate_succ]
      rw [h]
      simp only [decodeNat, ih]
      simp

/-- 一元编码的拼接律。 -/
theorem encodeNats_append (l₁ l₂ : List ℕ) :
    encodeNats (l₁ ++ l₂) = encodeNats l₁ ++ encodeNats l₂ := by
  induction l₁ with
  | nil => simp [encodeNats]
  | cons x xs ih => simp [encodeNats, ih]

/-- 解码恰好 `l.length` 个自然数。 -/
theorem decodeNats_encode_append (l : List ℕ) (rest : List Bool) :
    decodeNats l.length (encodeNats l ++ rest) = some (l, rest) := by
  induction l generalizing rest with
  | nil => simp [decodeNats, encodeNats]
  | cons x xs ih =>
      simp only [List.length_cons, decodeNats]
      rw [show encodeNats (x :: xs) ++ rest = encodeNat x ++ (encodeNats xs ++ rest) from by
        simp [encodeNats, encodeNats_append]]
      rw [decodeNat_encode]
      simp only [ih]
      simp

/-- 规则摊平的逆：`chunks5` 把 `l.flatMap Rule.toNats` 拼回 `l`。 -/
theorem chunks5_flatMap (l : List Rule) :
    chunks5 l.length (l.flatMap Rule.toNats) = some l := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
      have hcons : (r :: rs).flatMap Rule.toNats
          = r.s :: r.a :: r.s' :: r.a' :: r.dir :: rs.flatMap Rule.toNats := by
        simp [List.flatMap, List.map_cons, Rule.toNats]
      rw [List.length_cons, hcons]
      simp only [chunks5, ih]
      rfl

/-- 规则表的摊平长度：`5 × 规则数`。 -/
theorem flatMap_toNats_length (l : List Rule) :
    (l.flatMap Rule.toNats).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
      have hsplit : (r :: rs).flatMap Rule.toNats
          = Rule.toNats r ++ rs.flatMap Rule.toNats := by
        simp [List.flatMap, List.map_cons]
      rw [hsplit, List.length_append, ih]
      simp [Rule.toNats]
      omega

/-- **§1 主定理：解码后再编码 = 原样。** -/
theorem decode_encode (c : MachineCode) : decodeMachine (encodeMachine c) = some c := by
  have hlen : ([c.k, c.m, c.start, c.accept, c.reject, c.blank, c.inp0, c.inp1,
      c.rules.length] : List ℕ).length = 9 := by simp
  have h1 : decodeNats 9 (encodeNats [c.k, c.m, c.start, c.accept, c.reject, c.blank,
      c.inp0, c.inp1, c.rules.length] ++ encodeNats (c.rules.flatMap Rule.toNats))
      = some ([c.k, c.m, c.start, c.accept, c.reject, c.blank, c.inp0, c.inp1,
          c.rules.length], encodeNats (c.rules.flatMap Rule.toNats)) := by
    rw [← hlen, decodeNats_encode_append]
  have h2 : decodeNats (5 * c.rules.length) (encodeNats (c.rules.flatMap Rule.toNats))
      = some (c.rules.flatMap Rule.toNats, []) := by
    rw [← flatMap_toNats_length,
      show encodeNats (c.rules.flatMap Rule.toNats)
        = encodeNats (c.rules.flatMap Rule.toNats) ++ [] from (List.append_nil _).symm,
      decodeNats_encode_append]
  unfold decodeMachine encodeMachine
  rw [MachineCode.toNats, encodeNats_append, h1]
  simp only []
  rw [h2]
  simp only []
  rw [chunks5_flatMap]


/-! ## §2 单步模拟：读编码、查表、改带改状态

模拟配置 `SimCfg` 是**纯自然数**的带子表示（状态、头下符号、左右带）。模拟机不构造
`Fin k`/`Fin m`：它把被模拟机器的**编码** `c` 当数据查表，所有越界值当场取模归一。
投影 `project` 把 `SimCfg` 映回 `Cfg (Fin c.k) (Fin c.m)`，`raw` 反过来（只取 `val`）。 -/

/-- 被模拟机器的带子配置（带子符号是自然数）。 -/
structure SimCfg where
  state : ℕ
  left : List ℕ
  head : ℕ
  right : List ℕ
  deriving DecidableEq, Repr

/-- 带子格数：左带 + 头下一格 + 右带。 -/
def SimCfg.cellsUsed (cfg : SimCfg) : ℕ := cfg.left.length + 1 + cfg.right.length

namespace MachineCode

variable (c : MachineCode)

/-- 查表：`(状态, 读符号)` 的第一条规则；查不到就当「原地不动」。 -/
def lookupRule (s a : ℕ) : Rule :=
  (c.rules.find? (fun r => r.s = s ∧ r.a = a)).getD ⟨s, a, s, a, 2⟩

/-- 方向码：`0 = 左`、`1 = 右`、其它 `= 不动`。 -/
def dirOf (n : ℕ) : Dir := if n = 0 then Dir.left else if n = 1 then Dir.right else Dir.stay

/-- 由编码造出被模拟的机器（越界值取模，故对任何 `k, m ≥ 1` 都是全函数）。 -/
def mkTM (hk : 0 < c.k) (hm : 0 < c.m) : TM (Fin c.k) (Fin c.m) where
  start := ⟨c.start % c.k, Nat.mod_lt _ hk⟩
  accept := ⟨c.accept % c.k, Nat.mod_lt _ hk⟩
  reject := ⟨c.reject % c.k, Nat.mod_lt _ hk⟩
  blank := ⟨c.blank % c.m, Nat.mod_lt _ hm⟩
  inp b := ⟨(if b then c.inp1 else c.inp0) % c.m, Nat.mod_lt _ hm⟩
  δ s a :=
    let r := c.lookupRule s.val a.val
    (⟨r.s' % c.k, Nat.mod_lt _ hk⟩, ⟨r.a' % c.m, Nat.mod_lt _ hm⟩, dirOf r.dir)

/-- `SimCfg` 的投影：映回被模拟机器的配置（值取模）。 -/
def project (hk : 0 < c.k) (hm : 0 < c.m) (cfg : SimCfg) : Cfg (Fin c.k) (Fin c.m) where
  state := ⟨cfg.state % c.k, Nat.mod_lt _ hk⟩
  left := cfg.left.map (fun x => ⟨x % c.m, Nat.mod_lt _ hm⟩)
  head := ⟨cfg.head % c.m, Nat.mod_lt _ hm⟩
  right := cfg.right.map (fun x => ⟨x % c.m, Nat.mod_lt _ hm⟩)

/-- `Cfg` 的嵌入（只取 `val`，丢弃范界证明）。 -/
def raw (cfg : Cfg (Fin c.k) (Fin c.m)) : SimCfg where
  state := cfg.state.val
  left := cfg.left.map Fin.val
  head := cfg.head.val
  right := cfg.right.map Fin.val

/-- 只归一状态与头下符号（带子内容保持原样）。 -/
abbrev normalize (cfg : SimCfg) : SimCfg where
  state := cfg.state % c.k
  left := cfg.left
  head := cfg.head % c.m
  right := cfg.right

/-- `Fin` 值再取模仍是自身。 -/
theorem fin_mod_self (hm : 0 < c.m) (x : Fin c.m) :
    (⟨x.val % c.m, Nat.mod_lt _ hm⟩ : Fin c.m) = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

/-- 投影 ∘ 嵌入 = 原配置。 -/
theorem project_raw (hk : 0 < c.k) (hm : 0 < c.m) (cfg : Cfg (Fin c.k) (Fin c.m)) :
    c.project hk hm (c.raw cfg) = cfg := by
  obtain ⟨st, l, hd, r⟩ := cfg
  have hst : (⟨st.val % c.k, Nat.mod_lt _ hk⟩ : Fin c.k) = st := by
    apply Fin.ext; exact Nat.mod_eq_of_lt st.isLt
  have hhd : (⟨hd.val % c.m, Nat.mod_lt _ hm⟩ : Fin c.m) = hd := c.fin_mod_self hm hd
  have hcomp : (fun n : ℕ => (⟨n % c.m, Nat.mod_lt _ hm⟩ : Fin c.m)) ∘ Fin.val = id := by
    funext x; exact c.fin_mod_self hm x
  simp only [MachineCode.project, MachineCode.raw]
  rw [hst, hhd, List.map_map, hcomp, List.map_id, List.map_map, hcomp, List.map_id]

/-- 投影不看状态/头下符号的「已归一项」。 -/
theorem project_normalize (hk : 0 < c.k) (hm : 0 < c.m) (cfg : SimCfg) :
    c.project hk hm (c.normalize cfg) = c.project hk hm cfg := by
  obtain ⟨st, l, hd, r⟩ := cfg
  simp only [MachineCode.project, MachineCode.normalize]
  congr 1
  · exact Fin.ext (Nat.mod_mod st c.k)
  · exact Fin.ext (Nat.mod_mod hd c.m)

/-- 非停机时的转移主体：查表、改状态、写符号、走一步（不改停机判定）。 -/
def stepCore (g : SimCfg) : SimCfg :=
  let r := c.lookupRule g.state g.head
  let s' := r.s' % c.k
  let a' := r.a' % c.m
  match dirOf r.dir with
  | Dir.stay => ⟨s', g.left, a', g.right⟩
  | Dir.left =>
      match g.left with
      | [] => ⟨s', [], c.blank % c.m, a' :: g.right⟩
      | b :: l' => ⟨s', l', b, a' :: g.right⟩
  | Dir.right =>
      match g.right with
      | [] => ⟨s', a' :: g.left, c.blank % c.m, []⟩
      | b :: r' => ⟨s', a' :: g.left, b, r'⟩

/-- **单步模拟**：查被模拟机器的编码表，改状态、改带。停机配置是不动点。 -/
def simStep (cfg : SimCfg) : SimCfg :=
  let g := c.normalize cfg
  if g.state = c.accept % c.k ∨ g.state = c.reject % c.k then g else c.stepCore g

/-- 停机时 `simStep` 只做归一。 -/
theorem simStep_of_halted (cfg : SimCfg)
    (h : cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k) :
    c.simStep cfg = c.normalize cfg := by
  obtain ⟨st, l, hd, rr⟩ := cfg
  simp only [MachineCode.simStep, MachineCode.normalize]
  split_ifs with hc
  · rfl
  · exact absurd h hc

/-- 非停机时 `simStep = stepCore ∘ normalize`。 -/
theorem simStep_of_not_halted (cfg : SimCfg)
    (h : ¬ (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k)) :
    c.simStep cfg = c.stepCore (c.normalize cfg) := by
  obtain ⟨st, l, hd, rr⟩ := cfg
  simp only [MachineCode.simStep, MachineCode.normalize]
  split_ifs with hc
  · exact absurd hc h
  · rfl

/-- 停机判定与被模拟机器一致。 -/
theorem halted_project_iff (hk : 0 < c.k) (hm : 0 < c.m) (cfg : SimCfg) :
    (c.mkTM hk hm).halted (c.project hk hm cfg) ↔
      (cfg.state % c.k = c.accept % c.k ∨ cfg.state % c.k = c.reject % c.k) := by
  simp [TM.halted, MachineCode.mkTM, MachineCode.project, Fin.ext_iff, Nat.mod_mod]

/-- **§2 核心正确性**：`simStep` 的投影 = 被模拟机器的一步。 -/
theorem project_simStep (hk : 0 < c.k) (hm : 0 < c.m) (cfg : SimCfg) :
    c.project hk hm (c.simStep cfg) = (c.mkTM hk hm).step (c.project hk hm cfg) := by
  obtain ⟨st, l, hd, rr⟩ := cfg
  have hhalt := c.halted_project_iff hk hm ⟨st, l, hd, rr⟩
  by_cases h : st % c.k = c.accept % c.k ∨ st % c.k = c.reject % c.k
  · rw [c.simStep_of_halted ⟨st, l, hd, rr⟩ h,
      TM.step_of_halted _ (hhalt.mpr h)]
    exact c.project_normalize hk hm ⟨st, l, hd, rr⟩
  · rw [c.simStep_of_not_halted ⟨st, l, hd, rr⟩ h, TM.step,
      ite_eq_right (fun h' => h (hhalt.mp h'))]
    simp only [MachineCode.stepCore, MachineCode.mkTM, MachineCode.normalize]
    cases hdir : dirOf (c.lookupRule (st % c.k) (hd % c.m)).dir
    · cases l with
      | nil => simp [hdir, MachineCode.stepCore, MachineCode.project, TM.move]
      | cons b l' => simp [hdir, MachineCode.stepCore, MachineCode.project, TM.move]
    · cases rr with
      | nil => simp [hdir, MachineCode.stepCore, MachineCode.project, TM.move]
      | cons b r' => simp [hdir, MachineCode.stepCore, MachineCode.project, TM.move]
    · simp [hdir, MachineCode.stepCore, MachineCode.project, TM.move]

/-! ## §3 空间账（系数显式）

模拟机把机器**编码**放在有限控制里（不占带子格）；带子用**一格模拟符号一格**，
每步最多把带子撑大 1 格（走到空白边时补一格）。所以：

- 单步：`cellsUsed (simStep cfg) ≤ cellsUsed cfg + 1`；
- `t` 步：`cellsUsed (run t cfg) ≤ cellsUsed cfg + t`；
- 接被模拟机器自己的空间界 `S = |x|^D + D` 与步数 `configCount k m S`：
  `cellsUsed ≤ (S + 1) + (k * (S + 1) * (m + 1)^S + 1)`。

若把编码也搬到带上（本文件不这么做），再 `+ |encodeMachine c|`，即
`simCells |enc| t = |enc| + t` 那一项。 -/

/-- 模拟机跑 `t` 步。 -/
def run : ℕ → SimCfg → SimCfg
  | 0, cfg => cfg
  | t + 1, cfg => run t (c.simStep cfg)

/-- 单步最多把带子撑大 1 格。 -/
theorem cellsUsed_simStep_le (cfg : SimCfg) :
    SimCfg.cellsUsed (c.simStep cfg) ≤ SimCfg.cellsUsed cfg + 1 := by
  obtain ⟨st, l, hd, rr⟩ := cfg
  by_cases h : st % c.k = c.accept % c.k ∨ st % c.k = c.reject % c.k
  · rw [c.simStep_of_halted _ h]
    simp only [MachineCode.normalize, SimCfg.cellsUsed]
    omega
  · rw [c.simStep_of_not_halted _ h]
    simp only [MachineCode.normalize, MachineCode.stepCore, SimCfg.cellsUsed]
    cases hdir : dirOf (c.lookupRule (st % c.k) (hd % c.m)).dir
    · cases l with
      | nil => simp [hdir]; omega
      | cons b l' => simp [hdir]; omega
    · cases rr with
      | nil => simp [hdir]
      | cons b r' => simp [hdir]; omega
    · simp [hdir]

/-- `t` 步最多撑大 `t` 格（显式）。 -/
theorem cellsUsed_run_le (t : ℕ) (cfg : SimCfg) :
    SimCfg.cellsUsed (c.run t cfg) ≤ SimCfg.cellsUsed cfg + t := by
  induction t generalizing cfg with
  | zero => simp [MachineCode.run]
  | succ t ih =>
      have h1 := ih (c.simStep cfg)
      have h2 := c.cellsUsed_simStep_le cfg
      simp only [MachineCode.run]
      omega

/-- 卡片要求的那条（编码放进有限控制 ⇒ 只加 `|enc|` 若搬上带）：显式整数。 -/
theorem simCells_bound (t : ℕ) (cfg : SimCfg) :
    SimCfg.cellsUsed (c.run t cfg) ≤ (encodeMachine c).length + t + SimCfg.cellsUsed cfg := by
  have h := c.cellsUsed_run_le t cfg
  omega

/-- **下游接账专用**：被模拟机器空间 ≤ `S = |x|^D + D`、步数 ≤ `configCount k m S = k*(S+1)*(m+1)^S + 1`
⇒ 模拟机带子 ≤ `(S + 1) + (k*(S+1)*(m+1)^S + 1)`。 -/
theorem simCells_bound_of_configCount (S t : ℕ) (cfg : SimCfg)
    (hS : SimCfg.cellsUsed cfg ≤ S + 1) (ht : t ≤ c.k * (S + 1) * (c.m + 1) ^ S + 1) :
    SimCfg.cellsUsed (c.run t cfg) ≤ (S + 1) + (c.k * (S + 1) * (c.m + 1) ^ S + 1) := by
  have h := c.cellsUsed_run_le t cfg
  omega

/-- §1 与 §2 的接线：对任何**解码自比特串**的机器，模拟步同样正确。 -/
theorem project_simStep_of_decode (bs : List Bool) (c' : MachineCode)
    (hdec : decodeMachine bs = some c') (hk : 0 < c'.k) (hm : 0 < c'.m) (cfg : SimCfg) :
    c'.project hk hm (c'.simStep cfg) = (c'.mkTM hk hm).step (c'.project hk hm cfg) :=
  c'.project_simStep hk hm cfg

end MachineCode

/-! ## 判据：公理不越界 -/

#print axioms decode_encode
#print axioms MachineCode.project_simStep
#print axioms MachineCode.cellsUsed_simStep_le
#print axioms MachineCode.cellsUsed_run_le
#print axioms MachineCode.simCells_bound
#print axioms MachineCode.simCells_bound_of_configCount
#print axioms MachineCode.project_simStep_of_decode

end UniversalSpaceSim
end PvsNP
