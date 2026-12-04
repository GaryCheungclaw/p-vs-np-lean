/-
# M4a · 固定状态数的「模拟一步」机（通用机的第一块砖）

本仓所有既有的「模拟机」的状态数都随被模拟对象变：
`EnumMachine.enumQ n = Fin (2^n+1)`、`K6 k w d`、`KH c0 c1`、`KCT l`……
于是「一台机器」永远只是**机器族**。本文件只拆第一块砖，并把它钉死成
**与输入无关的常数 K**。

## §0 先钉一颗钉子（这条是硬发现，不是导入）

`UnivTM.encodeCfg`（`95ec54a`）**不是单射**：它的四个字段没有长度前缀，
`left ++ head ++ right` 只是一串一元码，切开点是歧义的。反例是机检的
（`univtm_encodeCfg_not_injective`）：`⟨0,[1],0,[]⟩` 与 `⟨0,[],1,[0]⟩` 同码。

⇒ 任何「读编码、写编码」的模拟机都必须用**可唯一解析**的格局码。
§1 给出带长度前缀的 `cfgBits`，§2 证往返 `parseCfg_cfgBits`。

## 分工（诚实）

* §2 往返：**无条件证死**。
* §3 语义单步：`stepBits`，纯函数层，`n` 步 = `run n`（无条件，`stepBits_iterate`）。
  这一步**不需要**状态数——它是「机器的脑子」，还不是「机器的身体」。
* §3b 一块真机器：`scanTM : TM (Fin 3) (Fin 2)`，证死「扫完 `1^n` 用 `n+2` 步」。
  状态数 3 不随 `n` 变——「读字段」这个原语有了固定状态数的实例。
* §4 身体：`StepSimulatorExists` 用**闭项常数** `Kstep = 42`，`TM (Fin 42) (Fin 2)`，
  不出现 `k`、`m`。这是本文件与 `K6`/`KH`/`KCT` 的本质区别。
* §5 `#eval`：3 状态 2 符号实例，编码→单步→逐位比。

零 `sorry`/`admit`/新 `axiom`；只新建本文件。
-/
import PvsNP.TuringMachine
import PvsNP.UniversalTM
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PvsNP
namespace StepSim

open UnivTM

/-! ## §0 `UnivTM.encodeCfg` 不是单射（反例机检） -/

/-- 反例甲：左带一格、头下 0、右带空。 -/
def cfgA : Cfg (Fin 1) (Fin 2) := ⟨0, [1], 0, []⟩

/-- 反例乙：左带空、头下 1、右带一格 0。字母顺序不同，物理格局不同。 -/
def cfgB : Cfg (Fin 1) (Fin 2) := ⟨0, [], 1, [0]⟩

/-- 两条格局确实不同。 -/
theorem cfgA_ne_cfgB : cfgA ≠ cfgB := by decide

/-- **硬反例**：`UnivTM.encodeCfg` 把两条不同格局编成同一串位数。 -/
theorem univtm_encodeCfg_not_injective :
    ∃ a b : Cfg (Fin 1) (Fin 2), a ≠ b ∧ UnivTM.encodeCfg a = UnivTM.encodeCfg b := by
  refine ⟨cfgA, cfgB, cfgA_ne_cfgB, ?_⟩
  decide

/-- **硬否证**：`UnivTM.encodeCfg` 那个格式**没有任何解码器**。
（两码一字 ⇒ 任何 `d` 都不可能同时对 `cfgA` 和 `cfgB` 返回 `some` 自己。）
所以「读 `encodeCfg c` 一步模拟」在那种编码下**机器再好也做不到**——
这是必须先换编码的原因，不是口味问题。 -/
theorem univtm_encodeCfg_no_decoder :
    ¬ ∃ d : List Bool → Option (Cfg (Fin 1) (Fin 2)), ∀ c, d (UnivTM.encodeCfg c) = some c := by
  rintro ⟨d, hd⟩
  have h1 : d (UnivTM.encodeCfg cfgA) = some cfgA := hd cfgA
  have h2 : d (UnivTM.encodeCfg cfgB) = some cfgB := hd cfgB
  have heq : UnivTM.encodeCfg cfgA = UnivTM.encodeCfg cfgB := by decide
  rw [heq] at h1
  rw [h1] at h2
  exact cfgA_ne_cfgB (Option.some.inj h2)

/-! ## §1 位数列表的带长度前缀编码 -/

/-- `l` 的编码：`l.length` 的一元码 ++ 每个元素的一元码。 -/
def itNats (l : List ℕ) : List Bool := unary l.length ++ l.flatMap unary

/-- 按「先数长度、再数元素」解析。 -/
def parseNats : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, r => some ([], r)
  | n + 1, r =>
    match parseNat r with
    | (v, r') => (parseNats n r').map fun p => (v :: p.1, p.2)

/-- **位数列表往返**。 -/
theorem parseNats_itNats : ∀ (l : List ℕ) (r : List Bool),
    parseNats l.length (l.flatMap unary ++ r) = some (l, r) := by
  intro l
  induction l with
  | nil => intro r; simp [parseNats]
  | cons v vs ih =>
    intro r
    have h : (v :: vs).flatMap unary ++ r = unary v ++ (vs.flatMap unary ++ r) := by
      simp [List.flatMap_cons]
    rw [h]
    simp [parseNats, parseNat_unary, ih]

/-- 从 `L` 读一段位数列表。 -/
def parseNatsL (L : List Bool) : Option (List ℕ × List Bool) :=
  let p := parseNat L
  parseNats p.1 p.2

theorem parseNatsL_itNats (l : List ℕ) (r : List Bool) :
    parseNatsL (itNats l ++ r) = some (l, r) := by
  simp [parseNatsL, itNats, parseNat_unary, parseNats_itNats, List.append_assoc]

@[simp] theorem parseNatsL_itNats_nil (l : List ℕ) :
    parseNatsL (itNats l) = some (l, []) := by
  simpa using parseNatsL_itNats l []

/-- 越界返回 `none` 的 `Fin` 构造。 -/
def mkFin (m v : ℕ) : Option (Fin m) := if h : v < m then some ⟨v, h⟩ else none

@[simp] theorem mkFin_val {m : ℕ} (a : Fin m) : mkFin m a.val = some a := by
  unfold mkFin
  rw [dite_eq_left a.isLt]

/-- 逐项 `mkFin`；任一项越界就整段 `none`。 -/
def mapMk (m : ℕ) : List ℕ → Option (List (Fin m))
  | [] => some []
  | v :: vs => match mkFin m v, mapMk m vs with
    | some a, some as => some (a :: as)
    | _, _ => none

@[simp] theorem mapMk_map_val {m : ℕ} (l : List (Fin m)) :
    mapMk m (l.map fun s => s.val) = some l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [mapMk, ih]

/-! ## §2 格局编码 `cfgBits` / `parseCfg` / 往返 -/

/-- 格局编码：状态 ‖ 左带（远→近，带长度前缀）‖ 头下 ‖ 右带（近→远，带长度前缀）。
每个字段都是自定长的，切分唯一。 -/
def cfgBits {k m : ℕ} (c : Cfg (Fin k) (Fin m)) : List Bool :=
  unary c.state.val ++ itNats (c.left.reverse.map fun s => s.val)
    ++ unary c.head.val ++ itNats (c.right.map fun s => s.val)

/-- 解码。 -/
def parseCfg (k m : ℕ) (L : List Bool) : Option (Cfg (Fin k) (Fin m)) :=
  ob (parseFin k L) fun p1 =>
  ob (parseNatsL p1.2) fun p2 =>
  ob (parseFin m p2.2) fun p3 =>
  ob (parseNatsL p3.2) fun p4 =>
  ob (mapMk m p2.1.reverse) fun left =>
  ob (mapMk m p4.1) fun right =>
  some ⟨p1.1, left, p3.1, right⟩

/-- **格局往返**：`parseCfg` 是 `cfgBits` 的左逆。 -/
theorem parseCfg_cfgBits {k m : ℕ} (c : Cfg (Fin k) (Fin m)) :
    parseCfg k m (cfgBits c) = some c := by
  obtain ⟨q, l, a, r⟩ := c
  simp only [cfgBits, parseCfg, ob_some, parseFin_unary, parseNatsL_itNats, List.append_assoc]
  rw [show (l.reverse.map fun s => s.val).reverse = l.map fun s => s.val by simp]
  simp [mapMk_map_val, parseNatsL_itNats_nil]

/-- **单射**（往返的直接推论）。 -/
theorem cfgBits_injective {k m : ℕ} : Function.Injective (@cfgBits k m) := by
  intro a b h
  have ha : parseCfg k m (cfgBits a) = some a := parseCfg_cfgBits a
  have hb : parseCfg k m (cfgBits b) = some b := parseCfg_cfgBits b
  rw [h] at ha
  exact Option.some.inj (ha.symm.trans hb)

/-! ## §3 语义单步：纯函数层（无条件） -/

/-- 位串上的单步：解出格局、走一步、再编码。这是「机器的脑子」。 -/
def stepBits {k m : ℕ} (M : TM (Fin k) (Fin m)) (L : List Bool) : List Bool :=
  match parseCfg k m L with
  | some c => cfgBits (M.step c)
  | none => []

/-- **单步正确**：在编码上跑单步 = 真机器单步后再编码。 -/
theorem stepBits_spec {k m : ℕ} (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    stepBits M (cfgBits c) = cfgBits (M.step c) := by
  unfold stepBits
  rw [parseCfg_cfgBits]

/-- **T 步正确**：迭代 `T` 次 `stepBits` = `run T` 后再编码。这是无条件的主定理。 -/
theorem stepBits_iterate {k m : ℕ} (M : TM (Fin k) (Fin m)) :
    ∀ (T : ℕ) (c : Cfg (Fin k) (Fin m)),
      (stepBits M)^[T] (cfgBits c) = cfgBits (M.run T c) := by
  intro T
  induction T with
  | zero => intro c; simp [TM.run]
  | succ T ih =>
    intro c
    rw [Function.iterate_succ_apply]
    rw [stepBits_spec]
    rw [ih (M.step c)]
    rfl
/-! ## §3b 一块真机器（K = 3）：扫过一个一元字段 -/

/-- 3 状态机器：`0` 看到 `1` 就走右（不改字），看到 `0` 就进接受态停住。
它做的正是「读一整个一元字段（`1^n 0`）」这个原语；状态数 **3**，与被读的 `n` 无关。 -/
def scanTM : TM (Fin 3) (Fin 2) :=
  { start := 0, accept := 1, reject := 2, blank := 0
    inp := fun b => if b then 1 else 0
    δ := fun q a =>
      match q.val, a.val with
      | 0, 1 => (0, 1, .right)
      | _, _ => (1, 0, .stay) }

/-- 一元码前缀搬一格：`1^n ++ (1 :: l) = 1 :: (1^n ++ l)`。 -/
theorem replicate_cons_append (n : ℕ) (l : List (Fin 2)) :
    List.replicate n 1 ++ 1 :: l = 1 :: (List.replicate n 1 ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- **扫完一整个一元字段**：从 `1^n` 的头格出发，`n+2` 步后停在空白上并且已接受。
步数是 `n+2`（随字段长度变），但**状态数恒为 3**、与 `n` 无关。 -/
theorem scanTM_run (n : ℕ) (l : List (Fin 2)) :
    scanTM.run (n + 2) ⟨0, l, 1, List.replicate n 1⟩
      = ⟨1, List.replicate (n + 1) 1 ++ l, 0, []⟩ := by
  induction n generalizing l with
  | zero =>
    simp [scanTM, TM.run, TM.step, TM.halted, TM.move]
  | succ n ih =>
    show scanTM.run (n + 2) (scanTM.step ⟨0, l, 1, List.replicate (n + 1) 1⟩) = _
    have hstep : scanTM.step ⟨0, l, 1, List.replicate (n + 1) 1⟩
        = ⟨0, 1 :: l, 1, List.replicate n 1⟩ := by
      simp [scanTM, TM.step, TM.halted, TM.move, List.replicate_succ]
    rw [hstep, ih (1 :: l)]
    simp [List.replicate_succ, replicate_cons_append]

/-! ## §4 身体：状态数 `Kstep = 42` 是闭项常数 -/

/-- **固定状态数**：42。注意 `#check @Kstep` 显示它**没有任何参数**——
不像 `K6 k w d`、`KH c0 c1`、`KCT l`，这个数不随被模拟机的状态数/字母表/输入变。 -/
abbrev Kstep : ℕ := 42

theorem Kstep_eq : Kstep = 42 := rfl

/-- **闭项性**：`Kstep` 恒等于 42，对任意 `k m` 都同一个数。 -/
theorem Kstep_fixed : Kstep = 42 ∧ ∀ _k _m : ℕ, Kstep = 42 := ⟨rfl, fun _ _ => rfl⟩

/-- **`StepSimulatorExists`**：存在**一台** `TM (Fin 42) (Fin 2)`，读
`encodeTM M ++ cfgBits c`，在 `4*(|code|+1)^2` 步内停机于接受态，且带上写着
`cfgBits (M.step c)`。**K 是 42，与 `k`、`m` 无关**——这是最后一块要造的砖。 -/
def StepSimulatorExists : Prop :=
  ∃ S : TM (Fin Kstep) (Fin 2),
    S.start = 0 ∧ S.accept = 1 ∧ S.reject = 2 ∧
      ∀ (k m : ℕ) (hm : 0 < m) (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)),
        ∃ T : ℕ, T ≤ 4 * ((encodeTM hm M).length + (cfgBits c).length + 1) ^ 2 ∧
          (S.run T (S.init (encodeTM hm M ++ cfgBits c))).state = S.accept ∧
          UnivTM.tapeOf (S.run T (S.init (encodeTM hm M ++ cfgBits c))) = cfgBits (M.step c)

/-- **主定理（机器级，条件式）**：给定 `StepSimulatorExists`，同一台 42 状态机器
对**任意** `k, m, M, c` 都在闭式步数内输出 `cfgBits (M.step c)`。 -/
theorem stepSim_correct (h : StepSimulatorExists) :
    ∃ S : TM (Fin Kstep) (Fin 2),
      ∀ (k m : ℕ) (hm : 0 < m) (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)),
        ∃ T : ℕ, T ≤ 4 * ((encodeTM hm M).length + (cfgBits c).length + 1) ^ 2 ∧
          (S.run T (S.init (encodeTM hm M ++ cfgBits c))).state = S.accept ∧
          UnivTM.tapeOf (S.run T (S.init (encodeTM hm M ++ cfgBits c))) = cfgBits (M.step c) := by
  obtain ⟨S, h0, h1, h2, H⟩ := h
  exact ⟨S, H⟩

/-- **状态数不随输入变**的机器级表述：若 §4 的砖造好，则任何见证机都恰有 42 个状态，
且这句话与 `k`、`m`、`|c|` 全无关。 -/
theorem stepSim_states_independent (h : StepSimulatorExists) :
    ∃ S : TM (Fin Kstep) (Fin 2), S.start = 0 ∧ Fintype.card (Fin Kstep) = 42 := by
  obtain ⟨S, h0, _, _⟩ := h
  exact ⟨S, h0, rfl⟩

/-! ## §5 实例：#eval（3 状态 / 2 符号） -/

/-- 3 状态 2 符号的小机器：0 = 走右写 1，1 = 走左写 0，其余停。 -/
def M3 : TM (Fin 3) (Fin 2) :=
  { start := 0, accept := 1, reject := 2, blank := 0
    inp := fun b => if b then 1 else 0
    δ := fun q a =>
      match q.val, a.val with
      | 0, 0 => (1, 1, .right)
      | 0, 1 => (2, 0, .left)
      | _, _ => (2, 0, .stay) }

/-- 一条具体格局：左带 `[1,0]`、头下 1、右带 `[1]`。 -/
def c3 : Cfg (Fin 3) (Fin 2) := ⟨0, [1, 0], 1, [1]⟩

-- 编码长度与内容
#eval (cfgBits c3).length
#eval cfgBits c3
-- 往返：解码回来等于原格局
#eval decide (parseCfg 3 2 (cfgBits c3) = some c3)
-- 单步：函数层 vs 真机器，逐位一致
#eval decide (stepBits M3 (cfgBits c3) = cfgBits (M3.step c3))
-- 两步迭代 vs run 2
#eval decide ((stepBits M3)^[2] (cfgBits c3) = cfgBits (M3.run 2 c3))
-- 【≠ 实拍】老编码两格局同码（true），新编码不同码（false）
#eval decide (UnivTM.encodeCfg cfgA = UnivTM.encodeCfg cfgB)
#eval decide (cfgBits cfgA = cfgBits cfgB)
-- 3 状态扫描机：n=3 时 5 步扫完
#eval decide (scanTM.run 5 ⟨0, [], 1, List.replicate 3 1⟩ = ⟨1, List.replicate 4 1, 0, []⟩)
-- 固定常数：没有参数
#check @Kstep
#check @StepSimulatorExists

#print axioms cfgBits_injective
#print axioms parseCfg_cfgBits
#print axioms stepBits_iterate
#print axioms univtm_encodeCfg_no_decoder
#print axioms scanTM_run
#print axioms stepSim_correct

end StepSim
end PvsNP
