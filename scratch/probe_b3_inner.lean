import PvsNP.EnumInner

/-!
# 第 3 件 `#eval` 真跑（`Bpar` 复位 + `B1` 接 `loop_decides`）
-/

namespace PvsNP
namespace EnumLoop

def showQ (c : Cfg (Fin 7) (Option Bool)) : String :=
  let l := c.left.map (fun o => match o with | none => "_" | some true => "1" | some false => "0")
  let r := (c.head :: c.right).map (fun o => match o with | none => "_" | some true => "1" | some false => "0")
  s!"{repr c.state} | {String.join l} ⟨{String.join r}⟩"

def show1 (c : Cfg (Fin 4 ⊕ Fin 6) (Option Bool)) : String :=
  let l := c.left.map (fun o => match o with | none => "_" | some true => "1" | some false => "0")
  let r := (c.head :: c.right).map (fun o => match o with | none => "_" | some true => "1" | some false => "0")
  let st := match c.state with
    | Sum.inl q => s!"L{q}"
    | Sum.inr q => s!"R{q}"
  s!"{st} | {String.join l} ⟨{String.join r}⟩"

-- ===== 1. `Bpar`：m = 3 的奇偶判定，2m+2 = 8 步停机 =====
#eval showQ (Bpar.run 8 (homeAt Bpar.start [true, false, true]))
-- 偶数个 `true` → accept(5)；奇数个 → reject(6)
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, true])).state == Bpar.accept
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, false])).state == Bpar.reject
-- 关键修正性事实：终点**不是**「在家」形状（右端多一格空白），但**是** `homeBlanks … 1`
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, true]) == homeAt Bpar.accept [true, false, true])
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, true]) == homeBlanks Bpar.accept [true, false, true] 1)
-- 7 步还没停（安全半句撑到 8）
#eval (Bpar.run 7 (homeAt Bpar.start [true, false, true])).state == Bpar.accept
-- 空候选：2 步就停，且逐字回原位
#eval (Bpar.run 2 (homeAt Bpar.start []) == homeAt Bpar.accept [])

-- ===== 2. `Bpar` 一次都没改格子（扫过的位逐字回来） =====
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, true])).left
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, true])).right

-- ===== 3. `B1` + `loop_decides`：m = 3 走完整链 =====
def c0 : Cfg (Fin 4 ⊕ Fin 6) (Option Bool) := homeAt (Sum.inl B1.start) (List.replicate 3 false)
#eval show1 ((loopTM B1).run 0 c0)
#eval show1 ((loopTM B1).run 5 c0)
#eval show1 ((loopTM B1).run 10 c0)
#eval show1 ((loopTM B1).run 20 c0)
#eval ((loopTM B1).run 20 c0).state == (Sum.inr 4 : Fin 4 ⊕ Fin 6)
#eval ((loopTM B1).run 20 c0 == homeAt (Sum.inr 4) [true, false, false])
#eval ((List.range 8).map (fun k => (k, Count.incN k (List.replicate 3 false))))
-- 找到拒绝的那个候选（RHS 的存在性证据）
#eval ((List.range 8).filter (fun k => (Count.incN k (List.replicate 3 false)).any (fun s => (B1.run 1 (homeAt B1.start s)) == homeAt B1.reject s)))
#eval (B1.run 1 (homeAt B1.start [true, false, false]) == homeAt B1.reject [true, false, false])
-- `Bpar` 也能喂进 `loopTM`（松散跑，只验证「接得上」）
#eval ((loopTM Bpar).run 30 (homeAt (Sum.inl Bpar.start) (List.replicate 3 false))).state

end EnumLoop
end PvsNP
