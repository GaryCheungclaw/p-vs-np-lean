/-
  PvsNP/Audit5Fixes.lean

  S2-N85：把第五轮审计（`AUDIT5_新三份.md`）机检过的补丁落进仓库。

  ## §1 正序 `tapeFwd` 的解码器（审计 §A 的「结构脱节」）

  `TapeLayout.lean` §1 的反序 `layout` 有完整 codec（`parse_layout` + 新补的
  `parse_some_layout`），但 §2 的正序 `tapeFwd`（能做常数步移动的那种）**没有解码**。
  这里补 `parseTapeFwd` / `parseFwd` + roundtrip 定理。

  **一处必须的修订（与卡片原稿不同）**：卡片的 `parseFwd (w : List Sym)` 收不下状态——
  `tapeFwd` 只是磁带区，**不含状态块**（状态在控制里）。所以 `parseFwd` 必须外部吃一个
  状态 `st`：`parseFwd st w`。roundtrip 相应写成本文件的形状
  `parseFwd cfg.state (tapeFwd cfg) = some cfg`。这不是弱化：解码磁带区本身
  （`parseTapeFwd`）是完整无参数的，状态只是装配参数。

  ## §2 `AskedNonvac` 的非退化反例（审计 §C 的 C1）

  `AlgAskedFree` 的两条「不白送」定理用的 `S` 都是极值族 `topEqStatement`。
  这里给一个**正经机器命题**的例子：`wMachine` 在 `t = 0` 时状态还是起始态 `0`，
  永远不是接受态 `1`——于是 `machineStatement wMachine 0 wCfg` 对**任何** oracle 都假，
  `AskedNonvac` 的第二合取项（要 `∃f, S (alg f)`）永不成立；
  而 `Asked` 由上游无条件成立（`machineStatement_algebrizingOnAlgAsked`）。
  这就是「`¬ Sharp` 的 `machineStatement` 被 `AskedNonvac` 挡住」的第一个实例。

  零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.TapeLayout
import PvsNP.AlgAskedFree

set_option autoImplicit false

namespace PvsNP

/-! ## §1 正序 `tapeFwd` 的解码器 -/

open TapeLayout
open PvsNP.UniversalSpaceSim

/-- 解析正序磁带区：`data^* mark data data^*`（左带正序，头标后紧跟当前符）。 -/
def parseTapeFwd : List Sym → Option (List ℕ × ℕ × List ℕ)
  | [] => none
  | Sym.data a :: r => (parseTapeFwd r).map (fun t => (a :: t.1, t.2.1, t.2.2))
  | Sym.mark :: Sym.data h :: r =>
      (if (r.all Sym.isData) = true then some ([], h, r.map Sym.toNat) else none)
  | _ => none

/-- 纯数据前缀：攒进左带（正序），其余照旧解析。 -/
theorem parseTapeFwd_map_data : ∀ (xs : List ℕ) (rest : List Sym),
    parseTapeFwd (xs.map Sym.data ++ rest) =
      (parseTapeFwd rest).map (fun t => (xs ++ t.1, t.2.1, t.2.2))
  | [], rest => by simp
  | a :: t, rest => by
      have ih := parseTapeFwd_map_data t rest
      cases hpt : parseTapeFwd rest with
      | none =>
          rw [hpt] at ih
          show (parseTapeFwd (t.map Sym.data ++ rest)).map
              (fun s => (a :: s.1, s.2.1, s.2.2)) = none
          rw [ih]
          rfl
      | some s =>
          obtain ⟨s1, s2, s3⟩ := s
          simp only [hpt, Option.map_some] at ih ⊢
          show (parseTapeFwd (t.map Sym.data ++ rest)).map
              (fun s => (a :: s.1, s.2.1, s.2.2)) = some ((a :: t) ++ s1, s2, s3)
          rw [ih]
          rfl

/-- `mark · 当前` 收尾：右带全是数据时解回 `([], h, ys)`。 -/
theorem parseTapeFwd_mark (h : ℕ) (ys : List ℕ) :
    parseTapeFwd (Sym.mark :: Sym.data h :: ys.map Sym.data) = some ([], h, ys) := by
  have hall : (ys.map Sym.data).all Sym.isData = true := all_isData_map_data ys
  have hto : (ys.map Sym.data).map Sym.toNat = ys := map_toNat_map_data ys
  show (if (ys.map Sym.data).all Sym.isData = true then
      some ([], h, (ys.map Sym.data).map Sym.toNat) else none) = some ([], h, ys)
  rw [hto]
  simp [hall]

/-- **§1a 正序 `tapeFwd` 逆向前提**：`data^* mark data data^*` 解回三分量。 -/
theorem parseTapeFwd_map_data_mark (xs : List ℕ) (h : ℕ) (ys : List ℕ) :
    parseTapeFwd (xs.map Sym.data ++ Sym.mark :: Sym.data h :: ys.map Sym.data)
      = some (xs, h, ys) := by
  rw [parseTapeFwd_map_data, parseTapeFwd_mark]
  simp

/-- 解磁带区并装回配置：状态由外部给（`tapeFwd` 不含状态块）。 -/
def parseFwd (st : ℕ) (w : List Sym) : Option SimCfg :=
  (parseTapeFwd w).map (fun t => SimCfg.mk st t.1 t.2.1 t.2.2)

/-- **§1b 正序 codec 的 roundtrip**：`tapeFwd` 的输出能被解回原配置（状态随参数进来）。 -/
theorem parseFwd_tapeFwd (cfg : SimCfg) :
    parseFwd cfg.state (tapeFwd cfg) = some cfg := by
  obtain ⟨st, l, hd, r⟩ := cfg
  have h : tapeFwd ⟨st, l, hd, r⟩
      = l.map Sym.data ++ Sym.mark :: Sym.data hd :: r.map Sym.data := by
    simp [tapeFwd]
  unfold parseFwd
  rw [h, parseTapeFwd_map_data_mark]
  rfl

/-! ## §2 `AskedNonvac` 的非退化反例（正经机器命题，不是 `topEqStatement`） -/

/-- `wMachine` 在 `t = 0` 时还在起始态 `0`（≠ 接受态 `1`），所以对任何 oracle 都不接受。 -/
theorem wMachine_zero_not_accept (O : List Bool → Bool) :
    ¬ machineStatement wMachine 0 wCfg O := by
  intro h
  unfold machineStatement OTM.orun at h
  have h' : ((0 : wState) = wMachine.accept) := h
  have hne : ((0 : wState) = wMachine.accept) = False := by decide
  rw [hne] at h'
  exact h'

/-- **§2 非退化差异定理**：`machineStatement` 族里也有 `Asked` 成立而
    `AskedNonvac` 不成立的例子（`wMachine`、`t = 0`）。
    与 `asked_not_imply_askedNonvac` 的 `topEqStatement` 极值靶不同，这里的 `S`
    就是一台正经机器的命题。 -/
theorem asked_not_imply_askedNonvac_machine :
    ∃ (Q Γ : Type) (_ : DecidableEq Q) (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ),
      AlgebrizingOnAlgAsked M t c (machineStatement M t c) ∧
      ¬ AskedNonvac M t c (machineStatement M t c) := by
  refine ⟨wState, Bool, inferInstance, wMachine, 0, wCfg,
    machineStatement_algebrizingOnAlgAsked wMachine 0 wCfg, ?_⟩
  intro h
  obtain ⟨p, nbits, m, hp, f, hnb, hS⟩ := h.2
  exact wMachine_zero_not_accept _ hS

/-! ## 公理自检 -/

#print axioms parseTapeFwd_map_data_mark
#print axioms parseFwd_tapeFwd
#print axioms wMachine_zero_not_accept
#print axioms asked_not_imply_askedNonvac_machine

end PvsNP
